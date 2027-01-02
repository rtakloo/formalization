import Manin.HomQuadricActualAnticanonicalHeight
import Manin.HomQuadricSchemeOrbit
import Manin.PlaceHaar
import Mathlib.Topology.Algebra.RestrictedProduct

/-!
# Adelic points of the split quadric

For the complement of the diagonal, compare evaluation on all global
regular functions with matrix coordinates, first locally and then over
the adeles. The restricted product uses extension to one integral model.
The section and its induced max metric are evaluated on the resulting
scheme points before taking the product of inverse norms.
-/

namespace Manin
noncomputable section

universe u

section Regular

open AlgebraicGeometry CategoryTheory TopologicalSpace

variable {k R S : Type u} [Field k] [CommRing R] [CommRing S] (φ : k →+* R)

/-- Actual points of the open complement over a specified scalar map. -/
abbrev HomQacPoints :=
  {p : Spec (.of R) ⟶ (homQsoU k).toScheme //
    p ≫ homQsoUStr k = Spec.map (CommRingCat.ofHom φ)}

/-- Evaluate all global functions on the affine scheme U. -/
def homQacEval (x : HomQacPoints φ) : Γ((homQsoU k).toScheme, ⊤) →+* R :=
  (x.val.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

/-- Expression of a regular function on U in its affine presentation. -/
def homQacPoly (k : Type u) [Field k] : Γ((homQsoU k).toScheme, ⊤) →+* HomQsoA k :=
  ((homQsoIso k).hom.appTop ≫ (Scheme.ΓSpecIso (.of (HomQsoA k))).hom).hom

theorem hom_qac_eval (M : HomQsoPt R) (s : Γ((homQsoU k).toScheme, ⊤)) :
    homQacEval φ (homQsoUPts φ M) s = homQsoOfPt φ M (homQacPoly k s) := by
  have h : (homQsoUPts φ M).val.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom =
      (homQsoIso k).hom.appTop ≫ (Scheme.ΓSpecIso (.of (HomQsoA k))).hom ≫
        CommRingCat.ofHom (homQsoOfPt φ M) := by
    rw [hom_qso_upts_val, homQsoVPt, Scheme.comp_appTop, Category.assoc,
      Scheme.ΓSpecIso_naturality]
  exact CategoryTheory.congr_fun h s

/-- Each matrix entry is the value of one global regular function. -/
def homQacCoord (k : Type u) [Field k] (i j : Fin 2) : Γ((homQsoU k).toScheme, ⊤) :=
  ((Scheme.ΓSpecIso (.of (HomQsoA k))).inv ≫ (homQsoIso k).inv.appTop)
    ((homQsoM k).val i j)

theorem hom_qac_coord (M : HomQsoPt R) (i j : Fin 2) :
    homQacEval φ (homQsoUPts φ M) (homQacCoord k i j) = M.val i j := by
  have e : (Scheme.ΓSpecIso (.of (HomQsoA k))).inv ≫ (homQsoIso k).inv.appTop ≫
      (homQsoIso k).hom.appTop ≫ (Scheme.ΓSpecIso (.of (HomQsoA k))).hom = 𝟙 _ := by
    rw [← Category.assoc (homQsoIso k).inv.appTop, ← Scheme.comp_appTop,
      Iso.hom_inv_id, Scheme.id_appTop, Category.id_comp, Iso.inv_hom_id]
  have h : homQacPoly k (homQacCoord k i j) = (homQsoM k).val i j :=
    CategoryTheory.congr_fun e ((homQsoM k).val i j)
  rw [hom_qac_eval, h]
  exact congrArg (fun N : HomQsoPt R => N.val i j) (hom_qso_of_pt_map φ M)

theorem hom_qac_entry (x : HomQacPoints φ) (i j : Fin 2) :
    ((homQsoUPts φ).symm x).val i j = homQacEval φ x (homQacCoord k i j) := by
  rw [← hom_qac_coord φ ((homQsoUPts φ).symm x), Equiv.apply_symm_apply]

variable [TopologicalSpace R]

/-- Topology of evaluation on Γ(U), before making any choice of generators. -/
def homQacTop : TopologicalSpace (HomQacPoints φ) :=
  induced (fun x s => homQacEval φ x s) inferInstance

attribute [local instance] homQacTop homQsoTop

theorem hom_qac_regular (s : Γ((homQsoU k).toScheme, ⊤)) :
    Continuous (fun x => homQacEval φ x s) :=
  (continuous_apply s).comp (show Continuous (fun x t => homQacEval φ x t) from continuous_induced_dom)

theorem hom_qac_cont_entry (i j : Fin 2) :
    Continuous (fun x => ((homQsoUPts φ).symm x).val i j) := by
  simp_rw [hom_qac_entry]
  exact hom_qac_regular φ _

variable [IsTopologicalRing R]

theorem hom_qac_cont_poly (p : HomQsoA k) :
    Continuous (fun M : HomQsoPt R => homQsoOfPt φ M p) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  change Continuous (fun M : HomQsoPt R => homQsoEval φ M.val p)
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [homQsoEval, MvPolynomial.eval₂Hom_C]
    exact continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p a hp =>
    simp only [map_mul]
    refine hp.mul ?_
    simp only [homQsoEval, MvPolynomial.eval₂Hom_X']
    have h : Continuous (fun M : HomQsoPt R => M.val) := continuous_induced_dom
    exact ((continuous_apply a.2).comp (continuous_apply a.1)).comp h

/-- No prior topological comparison is assumed. Both directions follow from evaluation. -/
def homQacAffine : HomQsoPt R ≃ₜ HomQacPoints φ where
  toEquiv := homQsoUPts φ
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro s
    change Continuous (fun M : HomQsoPt R => homQacEval φ (homQsoUPts φ M) s)
    simp only [hom_qac_eval]
    exact hom_qac_cont_poly φ _
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    exact continuous_matrix (hom_qac_cont_entry φ)

/-- The entries induce precisely the topology of all regular functions. -/
theorem hom_qac_inducing :
    Topology.IsInducing (fun x : HomQacPoints φ => fun i j =>
      ((homQsoUPts φ).symm x).val i j) :=
  (Topology.IsInducing.induced (fun M : HomQsoPt R => M.val)).comp
    (homQacAffine φ).symm.isInducing

theorem hom_qac_open :
    IsOpenMap (homQsoUPts φ) ∧ IsOpenMap (homQsoUPts φ).symm :=
  ⟨(homQacAffine φ).isOpenMap, (homQacAffine φ).symm.isOpenMap⟩

/-- Contravariance of Spec on the underlying scheme morphism. -/
def homQacExtend (f : R →+* S) (x : HomQacPoints φ) : HomQacPoints (f.comp φ) :=
  ⟨Spec.map (CommRingCat.ofHom f) ≫ x.val, by
    rw [Category.assoc, x.property, ← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem hom_qac_extend (f : R →+* S) (M : HomQsoPt R) :
    homQacExtend φ f (homQsoUPts φ M) = homQsoUPts (f.comp φ) (homQsoPtMap f M) :=
  Subtype.ext (hom_qso_upts_map φ f M)

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem hom_qac_extend_symm (f : R →+* S) (x : HomQacPoints φ) :
    (homQsoUPts (f.comp φ)).symm (homQacExtend φ f x) =
      homQsoPtMap f ((homQsoUPts φ).symm x) := by
  rw [Equiv.symm_apply_eq, ← hom_qac_extend, Equiv.apply_symm_apply]

omit [IsTopologicalRing R] in
theorem hom_qac_extend_continuous [TopologicalSpace S] (f : R →+* S) (hf : Continuous f) :
    Continuous (homQacExtend φ f) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro s
  have h (x : HomQacPoints φ) :
      homQacEval (f.comp φ) (homQacExtend φ f x) s = f (homQacEval φ x s) := by
    unfold homQacEval homQacExtend
    simp only [Scheme.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality]
    rfl
  exact (hf.comp (hom_qac_regular φ s)).congr (fun x => (h x).symm)
end Regular

section RestrictedProduct

open Filter TopologicalSpace
open scoped RestrictedProduct
variable {k : Type u} [Field k] {I : Type*} {K : I → Type u} [∀ i, NormedField (K i)]
    (Pl : HomOhcPlaces k K) {X : I → Type*} [∀ i, TopologicalSpace (X i)]
    (O : ∀ i, Set (X i)) (e : ∀ i, HomOhcQuadric (K i) ≃ X i)
    (hO : ∀ᶠ i in cofinite, ∀ M, e i M ∈ O i ↔ HomOhcIntegral (Pl.abs i) M.1)
    (he : ∀ i, Topology.IsInducing (fun x : X i => fun a b => ((e i).symm x).val a b))

/-- Coordinatewise identification of the two descriptions of adelic points. -/
def homQacEquiv : HomOhcAdelicQuadric Pl ≃ (Πʳ i, [X i, O i]) where
  toFun y := ⟨fun i => e i (y.val i),
    (hO.and y.property).mono fun i h => (h.1 _).mpr h.2⟩
  invFun x := ⟨fun i => (e i).symm (x i), (hO.and x.2).mono fun i h =>
    (h.1 _).mp (by rw [Equiv.apply_symm_apply]; exact h.2)⟩
  left_inv y := Subtype.ext (funext fun i => (e i).symm_apply_apply (y.val i))
  right_inv x := RestrictedProduct.ext X O (fun i => (e i).apply_symm_apply (x i))

attribute [local instance] homQahAdelicTopology

/-- Both final topologies agree. On either side we may enlarge the exceptional set
by all places where the two local integral conditions differ. -/
def homQacHomeomorph :
    @Homeomorph (HomOhcAdelicQuadric Pl) (Πʳ i, [X i, O i]) (homQahAdelicTopology Pl)
      inferInstance where
  toEquiv := homQacEquiv Pl O e hO
  continuous_toFun := by
    apply continuous_iSup_dom.mpr
    intro s
    apply continuous_coinduced_dom.mpr
    letI := induced (homQahEntry Pl s) inferInstance
    let S := (s : Set I)ᶜ ∩ {i | ∀ M, e i M ∈ O i ↔ HomOhcIntegral (Pl.abs i) M.1}
    have hS : cofinite ≤ 𝓟 S :=
      le_principal_iff.mpr (inter_mem s.finite_toSet.compl_mem_cofinite hO)
    let f : HomQahStage Pl s → Πʳ i, [X i, O i]_[𝓟 S] := fun z =>
      ⟨fun i => e i (z.val.val i), eventually_principal.mpr fun i hi =>
        (hi.2 _).mpr (z.property i hi.1)⟩
    have hf : Continuous f := by
      apply RestrictedProduct.continuous_rng_of_principal.mpr
      apply continuous_pi
      intro i
      apply (he i).continuous_iff.mpr
      have hc : Continuous (homQahEntry Pl s) := continuous_induced_dom
      refine ((continuous_apply i).comp hc).congr ?_
      intro z
      change (fun a b => (z.val.val i).1 a b) =
        (fun a b => ((e i).symm (e i (z.val.val i))).1 a b)
      rw [Equiv.symm_apply_apply]
    exact (RestrictedProduct.continuous_inclusion hS).comp hf
  continuous_invFun := by
    classical
    apply RestrictedProduct.continuous_dom.mpr
    intro S hS
    let T := S ∩ {i | ∀ M, e i M ∈ O i ↔ HomOhcIntegral (Pl.abs i) M.1}
    have hT : Tᶜ.Finite := mem_cofinite.mp (inter_mem (le_principal_iff.mp hS) hO)
    let s := hT.toFinset
    letI := induced (homQahEntry Pl s) inferInstance
    let f : (Πʳ i, [X i, O i]_[𝓟 S]) → HomQahStage Pl s := fun z =>
      ⟨(homQacEquiv Pl O e hO).symm (RestrictedProduct.inclusion X O hS z), by
        intro i hi
        have hiT : i ∈ T := by_contra fun hn => hi (hT.mem_toFinset.mpr hn)
        change HomOhcIntegral (Pl.abs i) ((e i).symm (z i)).1
        apply (hiT.2 _).mp
        rw [Equiv.apply_symm_apply]
        exact eventually_principal.mp z.2 i hiT.1⟩
    have hf : Continuous f := by
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro i
      exact (he i).continuous.comp ((continuous_apply i).comp RestrictedProduct.continuous_coe)
    have hv : Continuous (Subtype.val : HomQahStage Pl s → HomOhcAdelicQuadric Pl) := by
      apply continuous_iSup_rng (i := s)
      exact continuous_coinduced_rng
    exact hv.comp hf

theorem hom_qac_apply (y : HomOhcAdelicQuadric Pl) (i : I) :
    homQacHomeomorph Pl O e hO he y i = e i (y.val i) := rfl

theorem hom_qac_symm_apply (x : Πʳ i, [X i, O i]) (i : I) :
    ((homQacHomeomorph Pl O e hO he).symm x).val i = (e i).symm (x i) := rfl

end RestrictedProduct

section Places

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Filter Set
open scoped RestrictedProduct
attribute [local instance] homQacTop homQsoTop homQahAdelicTopology

variable (F : Type u) [Field F] [NumberField F]

abbrev HomQacPlace := InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)
abbrev HomQacLocal (v : HomQacPlace F) := HomQacPoints ((homOhcNumberField F).emb v)

/-- Existence of a lift to the same model Spec A(𝓞_F) at each finite place. -/
def HomQacIntegral (w : HeightOneSpectrum (𝓞 F)) (x : HomQacLocal F (.inr w)) : Prop :=
  ∃ p : Spec (.of (w.adicCompletionIntegers F).toSubring) ⟶ homQsoV (𝓞 F),
    p ≫ homQsoStr (𝓞 F) (HomQsoA (𝓞 F)) = Spec.map (CommRingCat.ofHom (homQsoIntMap F w)) ∧
    Spec.map (CommRingCat.ofHom (w.adicCompletionIntegers F).toSubring.subtype) ≫ p =
      x.val ≫ homQsoToModel (algebraMap (𝓞 F) F)

def homQacBox : ∀ v, Set (HomQacLocal F v)
  | .inl _ => univ
  | .inr w => {x | HomQacIntegral F w x}

abbrev homQacLocalMap (v : HomQacPlace F) :=
  homQsoFieldPts ((homOhcNumberField F).emb v)

/-- Both directions on actual local points are continuous and open. -/
theorem hom_qac_local (v : HomQacPlace F) :
    letI : TopologicalSpace (HomOhcQuadric (HomOhcCompletion F v)) := homQsoTop _
    Continuous (homQacLocalMap F v) ∧ Continuous (homQacLocalMap F v).symm ∧
    IsOpenMap (homQacLocalMap F v) ∧ IsOpenMap (homQacLocalMap F v).symm := by
  let e := homQacAffine ((homOhcNumberField F).emb v)
  exact ⟨e.continuous, e.symm.continuous, e.isOpenMap, e.symm.isOpenMap⟩

theorem hom_qac_integral (w : HeightOneSpectrum (𝓞 F)) (x : HomQacLocal F (.inr w)) :
    HomQacIntegral F w x ↔ HomOhcIntegral ((homOhcNumberField F).abs (.inr w))
      ((homQacLocalMap F (.inr w)).symm x).val := by
  obtain ⟨M, rfl⟩ := (homQacLocalMap F (.inr w)).surjective x
  rw [Equiv.symm_apply_apply]
  exact hom_qso_integral_place F w M

theorem hom_qac_box (w : HeightOneSpectrum (𝓞 F)) :
    homQacBox F (.inr w) = ⋂ i, ⋂ j,
      (fun x : HomQacLocal F (.inr w) => ((homQacLocalMap F (.inr w)).symm x).val i j) ⁻¹'
        (w.adicCompletionIntegers F : Set (w.adicCompletion F)) := by
  ext x
  simp only [homQacBox, mem_setOf_eq, hom_qac_integral, HomOhcIntegral,
    hom_qso_abs_finite, mem_iInter, mem_preimage]
  rfl

theorem hom_qac_box_open (v : HomQacPlace F) : IsOpen (homQacBox F v) := by
  rcases v with a | w
  · exact isOpen_univ
  rw [hom_qac_box]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  have ho : IsOpen (w.adicCompletionIntegers F : Set (w.adicCompletion F)) :=
    Valued.valuationSubring_isOpen _
  exact ho.preimage
    (hom_qac_cont_entry ((homOhcNumberField F).emb (.inr w)) i j)

theorem hom_qac_box_compact (w : HeightOneSpectrum (𝓞 F)) :
    IsCompact (homQacBox F (.inr w)) := by
  let R := HomOhcCompletion F (.inr w)
  let A : Set (Matrix (Fin 2) (Fin 2) R) := {M | M.trace = 1 ∧ M.det = 0}
  have hc : IsClosed A :=
    (isClosed_eq continuous_id.matrix_trace continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  have he : Topology.IsClosedEmbedding
      (fun x : HomQacLocal F (.inr w) => ((homQacLocalMap F (.inr w)).symm x).val) :=
    hc.isClosedEmbedding_subtypeVal.comp
      (homQacAffine ((homOhcNumberField F).emb (.inr w))).symm.isClosedEmbedding
  let O : Set R := (w.adicCompletionIntegers F : Set (w.adicCompletion F))
  have ho : IsCompact O := isCompact_iff_compactSpace.mpr (place_integer_compact w)
  have ha : IsCompact {M : Matrix (Fin 2) (Fin 2) R | ∀ i j, M i j ∈ O} :=
    isCompact_pi_infinite fun _ : Fin 2 => isCompact_pi_infinite fun _ : Fin 2 => ho
  rw [hom_qac_box]
  convert he.isCompact_preimage ha using 1
  ext x
  simp only [mem_iInter, mem_preimage, mem_setOf_eq]
  rfl

/-- Only the infinite summand has to be discarded for the comparison of
the auxiliary boxes. The finite-place comparison above has no exceptions. -/
theorem hom_qac_cofinite :
    ∀ᶠ v in cofinite, ∀ M, homQacLocalMap F v M ∈ homQacBox F v ↔
      HomOhcIntegral ((homOhcNumberField F).abs v) M.val := by
  have h : (Set.range (Sum.inl : InfinitePlace F → HomQacPlace F)).Finite := finite_range _
  filter_upwards [h.compl_mem_cofinite] with v hv M
  rcases v with a | w
  · exact False.elim (hv ⟨a, rfl⟩)
  · exact hom_qso_integral_place F w M

/-- Mathlib's restricted product of the local morphism spaces. -/
abbrev HomQacRestricted := Πʳ v, [HomQacLocal F v, homQacBox F v]

theorem hom_qac_membership (y : ∀ v, HomOhcQuadric (HomOhcCompletion F v)) :
    (∀ᶠ v in cofinite, HomOhcIntegral ((homOhcNumberField F).abs v) (y v).val) ↔
    ∀ᶠ v in cofinite, homQacLocalMap F v (y v) ∈ homQacBox F v := by
  constructor
  · exact fun h => ((hom_qac_cofinite F).and h).mono fun v a => (a.1 _).mpr a.2
  · exact fun h => ((hom_qac_cofinite F).and h).mono fun v a => (a.1 _).mp a.2

def homQacRestricted : HomOhcAdelicQuadric (homOhcNumberField F) ≃ₜ HomQacRestricted F :=
  homQacHomeomorph (homOhcNumberField F) (X := HomQacLocal F) (homQacBox F) (homQacLocalMap F)
    (hom_qac_cofinite F) (fun v => hom_qac_inducing ((homOhcNumberField F).emb v))

theorem hom_qac_component (y : HomOhcAdelicQuadric (homOhcNumberField F)) (v) :
    homQacRestricted F y v = homQacLocalMap F v (y.val v) := rfl

theorem hom_qac_inverse (x : HomQacRestricted F) (v) :
    ((homQacRestricted F).symm x).val v = (homQacLocalMap F v).symm (x v) := rfl

theorem hom_qac_diagonal (M : HomOhcQuadric F) (v : HomQacPlace F) :
    (homQacRestricted F (homQohDiag (homOhcNumberField F) M) v).val =
      Spec.map (CommRingCat.ofHom ((homOhcNumberField F).emb v)) ≫
        (homQsoFieldPts (RingHom.id F) M).val :=
  ((hom_qso_field_pts (RingHom.id F) ((homOhcNumberField F).emb v)).1 M).symm

end Places

section AdelicMatrices

open Filter Set NumberField IsDedekindDomain TopologicalSpace
open scoped RestrictedProduct

variable (F : Type u) [Field F] [NumberField F]

/-- On each fixed stage of the family of local quadrics, an entry of the
matrix with values in the adele ring varies continuously. -/
theorem hom_qac_stage_adele (s : Finset (InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)))
    (i j : Fin 2) :
    @Continuous _ _ (induced (homQahEntry (homOhcNumberField F) s) inferInstance) inferInstance
      (fun z : HomQahStage (homOhcNumberField F) s =>
        ((homQsoAdelePts F).symm z.val).1 i j) := by
  letI := induced (homQahEntry (homOhcNumberField F) s) inferInstance
  have he := show Continuous (homQahEntry (homOhcNumberField F) s) from continuous_induced_dom
  have hc (v) : Continuous (fun z : HomQahStage (homOhcNumberField F) s =>
      (z.val.val v).1 i j) :=
    (continuous_apply_apply i j).comp ((continuous_apply v).comp he)
  let T : Set (HeightOneSpectrum (𝓞 F)) := {w | Sum.inr w ∉ s}
  have hT : cofinite ≤ 𝓟 T :=
    le_principal_iff.mpr (s.finite_toSet.preimage Sum.inr_injective.injOn).compl_mem_cofinite
  let f : HomQahStage (homOhcNumberField F) s →
      Πʳ w : HeightOneSpectrum (𝓞 F), [w.adicCompletion F, w.adicCompletionIntegers F]_[𝓟 T] :=
    fun z => ⟨fun w => (z.val.val (.inr w)).1 i j, eventually_principal.mpr fun w hw =>
      (hom_qso_abs_finite F w _).mp (z.property (.inr w) hw i j)⟩
  have hf : Continuous f :=
    RestrictedProduct.continuous_rng_of_principal.mpr (continuous_pi fun w => hc (.inr w))
  have hfin : Continuous (fun z : HomQahStage (homOhcNumberField F) s =>
      (((homQsoAdelePts F).symm z.val).1 i j).2) :=
    (RestrictedProduct.continuous_inclusion hT).comp hf
  exact (continuous_pi fun w => hc (.inl w)).prodMk hfin

/-- Assembly of the local matrices into an adelic matrix is continuous. -/
theorem hom_qac_adele_symm_continuous :
    @Continuous _ _ (homQahAdelicTopology (homOhcNumberField F)) (homQsoTop _)
      (homQsoAdelePts F).symm := by
  refine continuous_iSup_dom.mpr fun s => continuous_coinduced_dom.mpr ?_
  letI := induced (homQahEntry (homOhcNumberField F) s) inferInstance
  exact continuous_induced_rng.mpr (continuous_matrix (hom_qac_stage_adele F s))

/-- Evaluation of an adelic matrix at every place is continuous for the
final topology from the stages. The open neighborhoods below impose
integrality only at finite places. -/
theorem hom_qac_adele_continuous :
    @Continuous _ _ (homQsoTop _) (homQahAdelicTopology (homOhcNumberField F))
      (homQsoAdelePts F) := by
  classical
  letI := homQsoTop (HomQsoAdele F)
  letI := homQahAdelicTopology (homOhcNumberField F)
  have hm : Continuous (fun M : HomQsoPt (HomQsoAdele F) => M.1) := continuous_induced_dom
  refine continuous_iff_continuousAt.mpr fun M => ?_
  obtain ⟨s, z, hz⟩ := hom_qah_stages (homOhcNumberField F) (homQsoAdelePts F M)
  let U : Set (HomQsoPt (HomQsoAdele F)) :=
    {N | ∀ i j, ∀ w : HeightOneSpectrum (𝓞 F), Sum.inr w ∉ s →
      (N.1 i j).2.1 w ∈ w.adicCompletionIntegers F}
  have hU : IsOpen U := by
    unfold U
    rw [setOf_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    rw [setOf_forall]
    refine isOpen_iInter_of_finite fun j => ?_
    have ho := RestrictedProduct.isOpen_forall_imp_mem
      (R := fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
      (A := fun w => (w.adicCompletionIntegers F : Set (w.adicCompletion F)))
      (p := fun w => Sum.inr w ∉ s) (fun _ => Valued.valuationSubring_isOpen _)
    exact ho.preimage (hm.matrix_elem i j).snd
  have hM : M ∈ U := by
    intro i j w hw
    have h := z.property (.inr w) hw i j
    rw [hz] at h
    exact (hom_qso_abs_finite F w _).mp h
  refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hM)
  apply continuousOn_iff_continuous_restrict.mpr
  have hinf : (range (Sum.inl : InfinitePlace F → _ ⊕ HeightOneSpectrum (𝓞 F))).Finite :=
    finite_range _
  let t := s ∪ hinf.toFinset
  let g : U → HomQahStage (homOhcNumberField F) t :=
    fun N => ⟨homQsoAdelePts F N.val, by
      rintro (w | w) hw
      · exact (hw (Finset.mem_union.mpr (Or.inr (hinf.mem_toFinset.mpr ⟨w, rfl⟩)))).elim
      · intro i j
        exact (hom_qso_abs_finite F w _).mpr
          (N.property i j w fun h => hw (Finset.mem_union.mpr (Or.inl h)))⟩
  letI := induced (homQahEntry (homOhcNumberField F) t) inferInstance
  have hg : Continuous g :=
    continuous_induced_rng.mpr (continuous_pi fun v => continuous_pi fun i => continuous_pi fun j =>
      (hom_qso_ev_continuous F v).comp ((hm.matrix_elem i j).comp continuous_subtype_val))
  have ht : Continuous (Subtype.val : HomQahStage (homOhcNumberField F) t →
      HomOhcAdelicQuadric (homOhcNumberField F)) :=
    continuous_iSup_rng (i := t) continuous_coinduced_rng
  exact ht.comp hg

attribute [local instance] homQsoTop homQahAdelicTopology

/-- The matrix description over the topological ring of adeles and the
restricted family of local points carry the same topology. -/
def homQacAdeleHomeomorph :
    @Homeomorph _ _ (homQsoTop (HomQsoAdele F)) (homQahAdelicTopology (homOhcNumberField F)) where
  toEquiv := homQsoAdelePts F
  continuous_toFun := hom_qac_adele_continuous F
  continuous_invFun := hom_qac_adele_symm_continuous F

end AdelicMatrices

section Adeles

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Filter
attribute [local instance] homQacTop homQsoTop homQahAdelicTopology

variable (F : Type u) [Field F] [NumberField F]

abbrev HomQacAdele := HomQacPoints (algebraMap F (HomQsoAdele F))

/-- Evaluation on the adele ring identifies the topology of the actual
scheme points with the matrix-family topology used in the height theorem. -/
def homQacFamily : HomQacAdele F ≃ₜ HomOhcAdelicQuadric (homOhcNumberField F) :=
  (homQacAffine (algebraMap F (HomQsoAdele F))).symm.trans (homQacAdeleHomeomorph F)

theorem hom_qac_family (x : HomQacAdele F) :
    homQacFamily F x = homQsoAdelicPts F x := rfl

/-- The canonical map U(𝔸) → ∏' U(Fᵥ) for the common integral model. -/
def homQacComponents : HomQacAdele F ≃ₜ HomQacRestricted F :=
  (homQacFamily F).trans (homQacRestricted F)

theorem hom_qac_components (x : HomQacAdele F) (v : HomQacPlace F) :
    (homQacComponents F x v).val =
      Spec.map (CommRingCat.ofHom (homQsoEv F v)) ≫ x.val :=
  (hom_qso_adelic_component F x v).symm

/-- The inverse is the unique morphism with the specified local restrictions. -/
theorem hom_qac_glue (x : HomQacRestricted F) :
    ∃! p : HomQacAdele F, ∀ v, Spec.map (CommRingCat.ofHom (homQsoEv F v)) ≫ p.val =
      (x v).val := by
  have h (p : HomQacAdele F) :
      (∀ v, Spec.map (CommRingCat.ofHom (homQsoEv F v)) ≫ p.val = (x v).val) ↔
      homQacComponents F p = x := by
    simp_rw [← hom_qac_components]
    exact ⟨fun hp => RestrictedProduct.ext _ _ (fun i => Subtype.ext (hp i)),
      fun he i => congrArg (fun z : HomQacRestricted F => (z i).val) he⟩
  simp_rw [h]
  exact (homQacComponents F).bijective.existsUnique x

/-- Rational points map diagonally via the principal adele. -/
theorem hom_qac_rational (x : HomQacPoints (RingHom.id F)) :
    homQacFamily F (homQacExtend (RingHom.id F) (algebraMap F (HomQsoAdele F)) x) =
      homQohDiag (homOhcNumberField F) ((homQsoFieldPts (RingHom.id F)).symm x) := by
  exact (congrArg (homQsoAdelePts F) (hom_qac_extend_symm (RingHom.id F)
    (algebraMap F (HomQsoAdele F)) x)).trans
      (hom_qso_adele_diag F ((homQsoFieldPts (RingHom.id F)).symm x))

end Adeles

section Rows

open AlgebraicGeometry CategoryTheory
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type u} [Field K] {i : Fin 2 × Fin 2} {p q : Fin 2 → K}

/-- Entries used for the quotient charts, in the homogeneous coordinates of the metric. -/
theorem hom_qac_n (hd : homQpgDet p q ≠ 0) (a b : Fin 2) :
    homQsoN (homQpgPoint p q hd) a b = p a * q b / homQpgDet p q := by
  fin_cases a <;> fin_cases b <;> simp [homQsoN, homQpgPoint] <;> ring

variable (k : Type u) [Field k] [Algebra k K]

theorem hom_qac_chart (f : homQpgChart k i →ₐ[k] K) {x y : K}
    (hu : f (homQscU k i) = x) (hv : f (homQscV k i) = y) :
    homQsoChartRing (algebraMap k K) i x y = f.toRingHom := by
  have he := hom_qso_chart_eta f.toRingHom
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, AlgHom.coe_toRingHom, hu, hv] at he
  exact he

/-- The two product-chart evaluations agree, including points of the diagonal. -/
theorem hom_qac_xpt (hi : HomQpgOn i p q) :
    homQsoXPt (algebraMap k K) i (p (1 - i.1) / p i.1) (q (1 - i.2) / q i.2) =
      homQsmPoint k hi := by
  have h : ∀ a : Fin 2, a ≠ 1 - a := by decide
  have hu := hom_qip_u k hi (1 - i.1)
  have hv := hom_qip_v k hi (1 - i.2)
  rw [if_neg (h i.1)] at hu
  rw [if_neg (h i.2)] at hv
  have he := hom_qac_chart k (homQsmEval k hi) hu hv
  exact congrArg (fun f : homQpgChart k i →+* K =>
    Spec.map (CommRingCat.ofHom f) ≫ homQpsChart k i) he

/-- The field point of the open orbit has the same product point as the two rows used
to evaluate the anticanonical section. -/
theorem hom_qac_rows (hi : HomQpgOn i p q) (hd : homQpgDet p q ≠ 0) :
    (homQsoFieldPts (algebraMap k K) (homQpgPoint p q hd)).val ≫ (homQsoU k).ι =
      homQsmPoint k hi := by
  let n := Units.mk0 (p i.1 * q i.2 / homQpgDet p q) (div_ne_zero (mul_ne_zero hi.1 hi.2) hd)
  have hn : (n : K) = homQsoN (homQpgPoint p q hd) i.1 i.2 :=
    (hom_qac_n hd i.1 i.2).symm
  change (homQsoVPt (algebraMap k K) (homQpgPoint p q hd) ≫ (homQsoIso k).hom) ≫ _ = _
  rw [Category.assoc, hom_qso_iso_point k _ _ i n hn,
    ← hom_qac_xpt k hi, homQsoU1, homQsoV1, Units.val_inv_eq_inv_val, hn,
    hom_qac_n, hom_qac_n, hom_qac_n]
  congr 1 <;> field_simp [hi.1, hi.2, hd] <;> ring

end Rows

section Specialization

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
attribute [local instance] MvPolynomial.gradedAlgebra homQacTop homQsoTop homQahAdelicTopology

variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
  {i : Fin 2 × Fin 2} {p q : Fin 2 → K}

/-- Forget the open immersion, keeping the structure map to the base. -/
def homQacAmbient (x : HomQacPoints (algebraMap k K)) : HomQipOver k K :=
  ⟨x.val ≫ (homQsoU k).ι, (Category.assoc _ _ _).trans x.property⟩

theorem hom_qac_cover (x : HomQipOver k K) :
    ∃ i, HomQihOn x.val (homQgcOpen k i) := by
  obtain ⟨i, p, q, hi, h⟩ := hom_qip_exists k x.val x.property
  exact ⟨i, hom_qih_on k hi h⟩

/-- Specialize the intrinsic global section of #89 at the given point.
This definition uses neither matrix presentations nor norms. -/
def homQacSigma (x : HomQipOver k K) : HomQihAnti k x.val :=
  homQahAt k (hom_qac_cover k x).choose_spec

theorem hom_qac_sigma (x : HomQipOver k K) (a : HomQihOn x.val (homQgcOpen k i)) :
    homQacSigma k x = homQahAt k a := by
  unfold homQacSigma homQahAt
  exact hom_qih_section_independent (homQgcJacob k) x.val (hom_qac_cover k x).choose_spec
    (W := ⊤) (fun _ _ => trivial) _ a

theorem hom_qac_frame (x : HomQipOver k K) (hi : HomQpgOn i p q)
    (hx : x.val = homQsmPoint k hi) :
    homQihFrame k hi hx (homQacSigma k x) = homQcmCoeff i p q := by
  rw [hom_qac_sigma k x (hom_qih_on k hi hx), hom_qah_rows k hi hx]
  exact (hom_qih_at k hi hx).trans (hom_qsm_coeff k hi)

theorem hom_qac_section_chart (x : HomQipOver k K) (hi : HomQpgOn i p q)
    (hx : x.val = homQsmPoint k hi) (c : K) :
    homQahChart k i ⟨(p, q, c * homQcmCoeff i p q), hi⟩ =
      (⟨x, c • homQacSigma k x⟩ : HomQahTotal k K) := by
  obtain ⟨x, hx'⟩ := x
  change x = _ at hx
  subst x
  let y : HomQipOver k K := ⟨homQsmPoint k hi, hx'⟩
  refine congrArg (fun t => Sigma.mk (β := fun z : HomQipOver k K => HomQihAnti k z.val) y t) ?_
  change (homQihFrame k hi rfl).symm (c * homQcmCoeff i p q) = c • homQacSigma k y
  apply (homQihFrame k hi rfl).injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul, hom_qac_frame k y hi rfl, smul_eq_mul]

end Specialization

section LocalNorm

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
attribute [local instance] MvPolynomial.gradedAlgebra homQacTop homQsoTop homQahAdelicTopology

variable (F : Type u) [Field F] [NumberField F]

/-- Fiber value of cσ above the local point included into X. -/
def homQacSection (c : Fˣ) (v : HomQacPlace F) (x : HomQacLocal F v) :
    letI := ((homOhcNumberField F).emb v).toAlgebra
    HomQahTotal F (HomOhcCompletion F v) :=
  letI := ((homOhcNumberField F).emb v).toAlgebra
  let z := homQacAmbient F x
  ⟨z, (homOhcNumberField F).emb v c • homQacSigma F z⟩

def homQacNorm (c : Fˣ) (v : HomQacPlace F) (x : HomQacLocal F v) : ℝ :=
  letI := ((homOhcNumberField F).emb v).toAlgebra
  let z := homQacSection F c v x
  homQihMetric F z.1 ((homOhcNumberField F).abs v) z.2

end LocalNorm

section Patch

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
attribute [local instance] homQacTop homQsoTop

variable {K : Type u} [Field K] (i : Fin 2 × Fin 2) (M : HomOhcQuadric K)

def homQacLeft (a : Fin 2) := homQsoN M a i.2

def homQacRight (a : Fin 2) := homQsoN M i.1 a

theorem hom_qac_det :
    homQpgDet (homQacLeft i M) (homQacRight i M) = homQsoN M i.1 i.2 := by
  unfold homQpgDet homQacLeft homQacRight
  rw [hom_qso_n_rank M 0 i.2 i.1 1, hom_qso_n_rank M 1 i.2 i.1 0,
    ← sub_mul, hom_qso_n_one, one_mul]

theorem hom_qac_pair (h : homQsoN M i.1 i.2 ≠ 0) :
    homQpgPoint (homQacLeft i M) (homQacRight i M) ((hom_qac_det i M).trans_ne h) = M := by
  apply hom_qso_n_ext
  intro a b
  rw [hom_qac_n, hom_qac_det]
  exact (div_eq_iff h).mpr (hom_qso_n_rank M a i.2 i.1 b)

theorem hom_qac_exists : ∃ i : Fin 2 × Fin 2, homQsoN M i.1 i.2 ≠ 0 := by
  by_cases h : homQsoN M 0 1 = 0
  · refine ⟨(1, 0), fun e => ?_⟩
    have h1 := hom_qso_n_one M
    rw [h, show homQsoN M 1 0 = 0 from e, sub_zero] at h1
    exact zero_ne_one h1
  · exact ⟨(0, 1), h⟩

end Patch

section PatchTopology

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
attribute [local instance] homQacTop homQsoTop

variable {K : Type u} [NormedField K]
local instance homQacMatrix : TopologicalSpace (HomOhcQuadric K) := homQsoTop _
variable (i : Fin 2 × Fin 2)

theorem hom_qac_n_continuous (a b : Fin 2) :
    Continuous (fun M : HomOhcQuadric K => homQsoN M a b) := by
  have h : Continuous (fun M : HomOhcQuadric K => M.val) := continuous_induced_dom
  fin_cases a <;> fin_cases b <;> simp [homQsoN]
  · exact (h.matrix_elem 1 0).neg
  · exact h.matrix_elem 0 0
  · exact (h.matrix_elem 1 1).neg
  · exact h.matrix_elem 0 1

def homQacPatch (K : Type u) [NormedField K] : Set (HomOhcQuadric K) :=
  {M | homQsoN M i.1 i.2 ≠ 0}

theorem hom_qac_patch_open : IsOpen (homQacPatch i K) :=
  isOpen_ne_fun (hom_qac_n_continuous i.1 i.2) continuous_const

def homQacRepresentative (c : K) (M : homQacPatch i K) : HomQahChart K i :=
  ⟨(homQacLeft i M.val, homQacRight i M.val,
    c * homQcmCoeff i (homQacLeft i M.val) (homQacRight i M.val)), M.property, M.property⟩

theorem hom_qac_representative_continuous (c : K) :
    Continuous (homQacRepresentative i c) := by
  have h (a b : Fin 2) : Continuous (fun M : homQacPatch i K => homQsoN M.val a b) :=
    (hom_qac_n_continuous a b).comp continuous_subtype_val
  apply Continuous.subtype_mk
  refine (continuous_pi fun a => h a i.2).prodMk
    ((continuous_pi fun b => h i.1 b).prodMk (continuous_const.mul ?_))
  simp only [homQcmCoeff, homQcmLocal, hom_qac_det]
  exact continuous_const.mul (((h i.1 i.2).div ((h i.1 i.2).mul (h i.1 i.2))
    (fun M => mul_ne_zero M.property M.property)).pow 2)
end PatchTopology

section Continuity

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
attribute [local instance] MvPolynomial.gradedAlgebra homQacTop homQacMatrix homQahTopology

variable (F : Type u) [Field F] [NumberField F]

/-- On each nonzero entry patch the row pair varies continuously. This
checks the section in the total-space topology, before taking its norm. -/
theorem hom_qac_section_continuous (c : Fˣ) (v : HomQacPlace F) :
    letI := ((homOhcNumberField F).emb v).toAlgebra
    Continuous (homQacSection F c v) := by
  letI := ((homOhcNumberField F).emb v).toAlgebra
  have hs : Continuous (homQacSection F c v ∘ homQacLocalMap F v) := by
    refine continuous_iff_continuousAt.mpr fun M => ?_
    obtain ⟨i, h⟩ := hom_qac_exists M
    refine ContinuousOn.continuousAt (s := homQacPatch i (HomOhcCompletion F v)) ?_
      ((hom_qac_patch_open i).mem_nhds h)
    apply continuousOn_iff_continuous_restrict.mpr
    have hc : Continuous (homQahChart (K := HomOhcCompletion F v) F i) :=
      continuous_iSup_rng (i := i) continuous_coinduced_rng
    refine (hc.comp (hom_qac_representative_continuous i ((homOhcNumberField F).emb v c))).congr ?_
    intro t
    let z := homQacAmbient F (homQacLocalMap F v t.val)
    have hi : HomQpgOn i (homQacLeft i t.val) (homQacRight i t.val) :=
      ⟨t.property, t.property⟩
    have hx := hom_qac_rows F hi ((hom_qac_det i t.val).trans_ne t.property)
    rw [hom_qac_pair i t.val t.property] at hx
    exact hom_qac_section_chart F z hi hx ((homOhcNumberField F).emb v c)
  exact (hs.comp (hom_qac_local F v).2.1).congr (fun x =>
    congrArg (homQacSection F c v) ((homQacLocalMap F v).apply_symm_apply x))

theorem hom_qac_norm_continuous (c : Fˣ) (v : HomQacPlace F) :
    Continuous (homQacNorm F c v) := by
  letI := ((homOhcNumberField F).emb v).toAlgebra
  exact (hom_qah_every_place F v).comp (hom_qac_section_continuous F c v)

end Continuity

section Comparison

open AlgebraicGeometry CategoryTheory NumberField
attribute [local instance] MvPolynomial.gradedAlgebra homQacTop homQsoTop homQahAdelicTopology

variable (F : Type u) [Field F] [NumberField F]

/-- Use the actual image of the local point in the compactification. The
row calculation identifies this morphism before comparing its fiber norm. -/
theorem hom_qac_place (c : Fˣ) (y : HomOhcAdelicQuadric (homOhcNumberField F))
    (v : HomQacPlace F) :
    homQacNorm F c v (homQacRestricted F y v) = homQahPlace (homOhcNumberField F) c y v := by
  letI := ((homOhcNumberField F).emb v).toAlgebra
  obtain ⟨⟨p, q, i⟩, hi, _, _, hd, hy⟩ := hom_qsm_rows ((homOhcNumberField F).nonneg v) (y.val v)
  change homQpgPoint p q hd = y.val v at hy
  let z := homQacAmbient F (homQacRestricted F y v)
  have hx : z.val = homQsmPoint F hi := by
    change (homQsoFieldPts (algebraMap F (HomOhcCompletion F v)) (y.val v)).val ≫ (homQsoU F).ι = _
    rw [← hy]
    exact hom_qac_rows F hi hd
  change homQihMetric F z ((homOhcNumberField F).abs v)
    ((homOhcNumberField F).emb v c • homQacSigma F z) = _
  rw [hom_qac_sigma F z (hom_qih_on F hi hx)]
  exact hom_qah_any (homOhcNumberField F) c y v hi hd hy z hx

end Comparison

section Factor

open NumberField IsDedekindDomain Filter
attribute [local instance] homQacTop homQsoTop homQahAdelicTopology

variable (F : Type u) [Field F] [NumberField F]

/-- Every local point occurs as a component of an adelic family. -/
theorem hom_qac_lift (v : HomQacPlace F) (x : HomQacLocal F v) :
    ∃ y, homQacRestricted F y v = x := by
  classical
  let d := homQohDiag (homOhcNumberField F) (homOhcBase F).pt
  let M := (homQacLocalMap F v).symm x
  have hv : ∀ᶠ i in cofinite, i ≠ v := (Set.finite_singleton v).compl_mem_cofinite
  refine ⟨⟨Function.update d.val v M, ?_⟩, ?_⟩
  · filter_upwards [d.property, hv] with i hi h
    rw [Function.update_of_ne h]
    exact hi
  · rw [hom_qac_component]
    change homQacLocalMap F v (Function.update d.val v M v) = x
    rw [Function.update_self]
    exact Equiv.apply_symm_apply _ _

/-- The actual local norm for an arbitrary point, including the normalized scalar factor. -/
theorem hom_qac_factor (c : Fˣ) (v : HomQacPlace F) (x : HomQacLocal F v) :
    homQacNorm F c v x =
      (homOhcNumberField F).abs v ((homOhcNumberField F).emb v c) *
        (homOhcMatMax ((homOhcNumberField F).abs v)
          ((homQacLocalMap F v).symm x).val ^ 2)⁻¹ ∧
    0 < homQacNorm F c v x := by
  obtain ⟨y, rfl⟩ := hom_qac_lift F v x
  rw [hom_qac_place, hom_qac_component, Equiv.symm_apply_apply]
  exact hom_qah_factor (homOhcNumberField F) c y v

/-- At every finite place the unscaled section has norm one exactly on the points
extending to the integral model. -/
theorem hom_qac_unit (w : HeightOneSpectrum (𝓞 F)) (x : HomQacLocal F (.inr w)) :
    HomQacIntegral F w x ↔ homQacNorm F 1 (.inr w) x = 1 := by
  rw [hom_qac_integral, (hom_qac_factor F 1 _ x).1, Units.val_one, map_one, map_one,
    one_mul, inv_eq_one, sq_eq_one_iff]
  constructor
  · intro h
    exact Or.inl (hom_ohc_matMax_one
      (fun a b : w.adicCompletion F => IsUltrametricDist.norm_add_le_max a b) _ h)
  · intro h i j
    exact (hom_ohc_entry_le _ i j).trans (h.elim Eq.le fun e => e.le.trans (by norm_num))

end Factor

section Height

open NumberField Filter Function
attribute [local instance] homQacTop homQsoTop homQahAdelicTopology

variable (F : Type u) [Field F] [NumberField F] (c : Fˣ)

/-- Product of inverse intrinsic norms on the restricted family of scheme points. -/
def homQacProduct (x : HomQacRestricted F) : ℝ :=
  ∏' v, (homQacNorm F c v (x v))⁻¹

/-- The same height on a single morphism over the adele ring. -/
def homQacHeight (x : HomQacAdele F) : ℝ :=
  homQacProduct F c (homQacComponents F x)

theorem hom_qac_transport (x : HomQacRestricted F) (v : HomQacPlace F) :
    homQacNorm F c v (x v) =
      homQahPlace (homOhcNumberField F) c ((homQacRestricted F).symm x) v := by
  rw [← hom_qac_place, Homeomorph.apply_symm_apply]

/-- Finiteness of the support is pointwise. The comparison of the integral
conditions holds simultaneously at every finite place. -/
theorem hom_qac_product (x : HomQacRestricted F) :
    (∀ᶠ v in cofinite, homQacNorm F c v (x v) = 1) ∧
    (support fun v => Real.log (homQacNorm F c v (x v))).Finite ∧
    (-(∑ᶠ v, Real.log (homQacNorm F c v (x v)))) =
      2 * homOhcQuadricBoundary (homOhcNumberField F) ((homQacRestricted F).symm x) () ∧
    HasProd (fun v => (homQacNorm F c v (x v))⁻¹)
      (Real.exp (2 * homOhcQuadricBoundary (homOhcNumberField F) ((homQacRestricted F).symm x) ())) := by
  simp only [hom_qac_transport]
  exact hom_qah_product (homOhcNumberField F) c _

theorem hom_qac_product_eq (x : HomQacRestricted F) :
    homQacProduct F c x = homQahHeight (homOhcNumberField F) c ((homQacRestricted F).symm x) := by
  simp only [homQacProduct, hom_qac_transport, homQahHeight]

theorem hom_qac_product_continuous : Continuous (homQacProduct F c) :=
  ((hom_qah_number_field F c).1.comp (homQacRestricted F).symm.continuous).congr
    (fun x => (hom_qac_product_eq F c x).symm)

theorem hom_qac_height (x : HomQacAdele F) :
    homQacHeight F c x = homQahHeight (homOhcNumberField F) c (homQacFamily F x) := by
  unfold homQacHeight
  rw [hom_qac_product_eq]
  change homQahHeight _ _ ((homQacRestricted F).symm
    (homQacRestricted F (homQacFamily F x))) = _
  rw [Homeomorph.symm_apply_apply]

/-- On U(𝔸) the height is continuous, invariant under rational rescaling
of the section and given by the exponential of twice the boundary coordinate. -/
theorem hom_qac_number_field :
    Continuous (homQacHeight F c) ∧ ∀ x : HomQacAdele F,
      homQacHeight F c x = homQacHeight F 1 x ∧
      homQacHeight F c x =
        Real.exp (2 * homOhcQuadricBoundary (homOhcNumberField F) (homQacFamily F x) ()) := by
  refine ⟨(hom_qac_product_continuous F c).comp (homQacComponents F).continuous, fun x => ?_⟩
  rw [hom_qac_height, hom_qac_height]
  exact (hom_qah_number_field F c).2 (homQacFamily F x)

end Height

end
end Manin
