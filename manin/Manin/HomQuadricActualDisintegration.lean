import Manin.HomQuadricAdelicComparison
import Manin.HomQuadricTamagawaMass
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Equation (13.5) on the split orbit U = (ℙ¹ × ℙ¹) \ Δ = T\SL₂

arXiv:2612.37749v1, §13. F is a number field and T is the diagonal torus of SL₂.

The identity dg = e^{h_z(g)} dν(y) d_r h is stated and proved for the morphisms Spec 𝔸_F → U of #81,
with the topology and the intrinsic metric of −K_X of #94:

* SL₂(𝔸_F) → U(𝔸_F) is an open quotient map, with the free orbits of 𝔸_Fˣ as fibers;
* the Borel σ-algebras of SL₂(𝔸_F), 𝔸_Fˣ, U(𝔸_F) and U(F_v) are those of #51;
* dω_{H,v} is ‖∂_u ∧ ∂_w‖ du dw for the norm on the fibers of the anticanonical sheaf;
* ν = ρ ∏ λ_v⁻¹ dω_{H,v}, θ = ρ⁻¹ ∏ λ_v |t|⁻¹dt and dg = ∏ |da ∧ db ∧ dd / b|_v exist and are
  unique, and θ and dg are Haar measures;
* (13.5) holds on SL₂(𝔸_F) and modulo T(F), where the fibers have the mass τ(T) = 1.

The measure identity for matrix families is #51, and τ(T) = 1 is #82. Proposition 13.1, the period
model and other orbits are not treated.
-/

namespace Manin

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Filter MeasureTheory Set
open Matrix MulOpposite
open scoped RightActions ENNReal NNReal Topology

attribute [local instance] MvPolynomial.gradedAlgebra homQacTop homQsoTop homQahAdelicTopology

/-! ### The adelic groups and their topologies -/

section Spaces

variable (F : Type u) [Field F] [NumberField F]

/-- 𝔸_F is locally compact. -/
instance homQadAdeleCompact : LocallyCompactSpace (HomQsoAdele F) := by
  haveI (w : HeightOneSpectrum (𝓞 F)) : CompactSpace (w.adicCompletionIntegers F) :=
    place_integer_compact w
  haveI : Fact (∀ w : HeightOneSpectrum (𝓞 F),
      IsOpen (w.adicCompletionIntegers F : Set (w.adicCompletion F))) :=
    ⟨fun _ => Valued.valuationSubring_isOpen _⟩
  haveI : LocallyCompactSpace (FiniteAdeleRing (𝓞 F) F) :=
    inferInstanceAs (LocallyCompactSpace (RestrictedProduct
      (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
      (fun w => (w.adicCompletionIntegers F : Set (w.adicCompletion F))) cofinite))
  exact inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))

instance homQadAdeleSecond : SecondCountableTopology (HomQsoAdele F) := hom_qso_adele_second F

instance homQadAdeleT2 : T2Space (HomQsoAdele F) := by
  haveI : T2Space (FiniteAdeleRing (𝓞 F) F) :=
    inferInstanceAs (T2Space (RestrictedProduct
      (fun w : HeightOneSpectrum (𝓞 F) => w.adicCompletion F)
      (fun w => (w.adicCompletionIntegers F : Set (w.adicCompletion F))) cofinite))
  haveI : T2Space (InfiniteAdeleRing F) :=
    inferInstanceAs (T2Space (∀ w : InfinitePlace F, w.Completion))
  exact inferInstanceAs (T2Space (InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F))

/-- The group SL₂(𝔸_F) of the matrices of determinant one over the ring 𝔸_F. -/
def HomQadGroup := SpecialLinearGroup (Fin 2) (HomQsoAdele F)

instance : Group (HomQadGroup F) :=
  inferInstanceAs (Group (SpecialLinearGroup (Fin 2) (HomQsoAdele F)))

/-- The topology of SL₂(𝔸_F) from the four entries in 𝔸_F. -/
instance : TopologicalSpace (HomQadGroup F) :=
  .induced (fun g => (Subtype.val g : Matrix (Fin 2) (Fin 2) (HomQsoAdele F))) inferInstance

/-- The Borel σ-algebra of SL₂(𝔸_F). -/
instance : MeasurableSpace (HomQadGroup F) := borel _

instance : BorelSpace (HomQadGroup F) := ⟨rfl⟩

/-- The group T(𝔸_F) = 𝔸_Fˣ of the ideles. -/
def HomQadTorus := (HomQsoAdele F)ˣ

instance : CommGroup (HomQadTorus F) := inferInstanceAs (CommGroup (HomQsoAdele F)ˣ)

/-- The idele topology, which is the unit topology of Mathlib for the ring 𝔸_F. -/
instance : TopologicalSpace (HomQadTorus F) := inferInstanceAs (TopologicalSpace (HomQsoAdele F)ˣ)

instance : IsTopologicalGroup (HomQadTorus F) :=
  inferInstanceAs (IsTopologicalGroup (HomQsoAdele F)ˣ)

/-- The Borel σ-algebra of the ideles. -/
instance : MeasurableSpace (HomQadTorus F) := borel _

instance : BorelSpace (HomQadTorus F) := ⟨rfl⟩

theorem hom_qad_group_embedding : Topology.IsClosedEmbedding
    (fun g : HomQadGroup F => (Subtype.val g : Matrix (Fin 2) (Fin 2) (HomQsoAdele F))) := by
  refine ⟨⟨⟨rfl⟩, Subtype.val_injective⟩, ?_⟩
  have h : range (fun g : HomQadGroup F => (Subtype.val g : Matrix (Fin 2) (Fin 2) _)) =
      {M | M.det = 1} := Subtype.range_val
  rw [h]
  exact isClosed_eq continuous_id.matrix_det continuous_const

theorem hom_qad_entry (i j : Fin 2) : Continuous fun g : HomQadGroup F => g.1 i j :=
  (hom_qad_group_embedding F).continuous.matrix_elem i j

instance : IsTopologicalGroup (HomQadGroup F) where
  continuous_mul := (hom_qad_group_embedding F).isInducing.continuous_iff.mpr
    (((hom_qad_group_embedding F).continuous.comp continuous_fst).matrix_mul
      ((hom_qad_group_embedding F).continuous.comp continuous_snd))
  continuous_inv := (hom_qad_group_embedding F).isInducing.continuous_iff.mpr
    (hom_qad_group_embedding F).continuous.matrix_adjugate

instance : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) (HomQsoAdele F)) :=
  inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → HomQsoAdele F))

instance : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (HomQsoAdele F)) :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → HomQsoAdele F))

instance : LocallyCompactSpace (HomQadGroup F) :=
  (hom_qad_group_embedding F).locallyCompactSpace

instance : SecondCountableTopology (HomQadGroup F) :=
  (hom_qad_group_embedding F).isEmbedding.secondCountableTopology

instance : T2Space (HomQadGroup F) := (hom_qad_group_embedding F).isEmbedding.t2Space

/-- The homomorphism t ↦ diag(t, t⁻¹) from the ideles to SL₂(𝔸_F). -/
def homQadTorus : HomQadTorus F →* HomQadGroup F := homQsoTorus (HomQsoAdele F)

theorem hom_qad_torus_embedding : Topology.IsClosedEmbedding (homQadTorus F) := by
  have h1 (i j : Fin 2) : Continuous fun t : HomQadTorus F => (homQadTorus F t).1 i j := by
    have h2 : Continuous fun t : (HomQsoAdele F)ˣ => (t : HomQsoAdele F) := Units.continuous_val
    have h3 : Continuous fun t : (HomQsoAdele F)ˣ => ((t⁻¹ : (HomQsoAdele F)ˣ) : HomQsoAdele F) :=
      Units.continuous_coe_inv
    fin_cases i <;> fin_cases j
    · exact h2
    · exact continuous_const
    · exact continuous_const
    · exact h3
  have hc : Continuous (homQadTorus F) :=
    (hom_qad_group_embedding F).isInducing.continuous_iff.mpr (continuous_matrix h1)
  have hg : Continuous fun g : HomQadGroup F => (g.1 0 0, op (g.1 1 1)) :=
    (hom_qad_entry F 0 0).prodMk (continuous_op.comp (hom_qad_entry F 1 1))
  refine ⟨.of_comp hc hg Units.isEmbedding_embedProduct, ?_⟩
  have h : range (homQadTorus F) = {g | g.1 0 1 = 0 ∧ g.1 1 0 = 0} := by
    ext g
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      have hd := hom_qso_det (R := HomQsoAdele F) g
      rw [h1, zero_mul, sub_zero] at hd
      refine ⟨⟨g.1 0 0, g.1 1 1, hd, (mul_comm _ _).trans hd⟩, Subtype.ext ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      exacts [rfl, h1.symm, h2.symm, rfl]
  rw [h]
  exact (isClosed_eq (hom_qad_entry F 0 1) continuous_const).inter
    (isClosed_eq (hom_qad_entry F 1 0) continuous_const)

instance : LocallyCompactSpace (HomQadTorus F) := (hom_qad_torus_embedding F).locallyCompactSpace

instance : SecondCountableTopology (HomQadTorus F) :=
  (hom_qad_torus_embedding F).isEmbedding.secondCountableTopology

instance : T2Space (HomQadTorus F) := (hom_qad_torus_embedding F).isEmbedding.t2Space

/-! ### The quotient map -/

/-- The morphism SL₂ → U = (ℙ¹ × ℙ¹) \ Δ of #81 on the points over 𝔸_F. The value at g is the
composite Spec 𝔸_F → SL₂ → U of scheme morphisms. -/
def homQadProj (g : HomQadGroup F) : HomQacAdele F :=
  ⟨homQsoSLPt (algebraMap F (HomQsoAdele F)) g ≫ homQsoProj F, by
    rw [Category.assoc, hom_qso_proj_over, hom_qso_slpt_over]⟩

theorem hom_qad_proj (g : HomQadGroup F) :
    homQadProj F g = homQacAffine (algebraMap F (HomQsoAdele F)) (homQsoOrb g) :=
  Subtype.ext (hom_qso_upts_proj _ g)

/-- The identification of SL₂(𝔸_F) with the matrix families of #51. -/
def homQadGroupMap : HomQadGroup F ≃* homOhcAdelicGroup (homOhcNumberField F) := homQsoAdeleGroup F

theorem hom_qad_family_proj (g : HomQadGroup F) :
    homQacFamily F (homQadProj F g) = homQhnAct (homOhcNumberField F) (homQadGroupMap F g) := by
  rw [hom_qad_proj]
  show homQsoAdelePts F ((homQacAffine _).symm (homQacAffine _ (homQsoOrb g))) = _
  rw [Homeomorph.symm_apply_apply, homQsoOrb, hom_qso_adele_act]
  congr 1
  have h := hom_qso_adele_diag F (homOhcBase F).pt
  rw [← h]
  congr 1
  refine hom_qso_pt_ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact (map_one (algebraMap F (HomQsoAdele F))).symm
  · exact (map_zero (algebraMap F (HomQsoAdele F))).symm
  · exact (map_zero (algebraMap F (HomQsoAdele F))).symm
  · exact (map_zero (algebraMap F (HomQsoAdele F))).symm

/-- Two elements of SL₂(𝔸_F) have the same image if and only if they differ by an idele on the
left. -/
theorem hom_qad_fiber (g g' : HomQadGroup F) :
    homQadProj F g' = homQadProj F g ↔ ∃! t, homQadTorus F t * g = g' := by
  rw [hom_qad_proj, hom_qad_proj, (homQacAffine _).injective.eq_iff]
  exact hom_qso_fiber (R := HomQsoAdele F) g' g

end Spaces

section Quotient

variable (F : Type u) [Field F] [NumberField F]

/-- SL₂(𝔸_F) → U(𝔸_F) is surjective. -/
theorem hom_qad_surjective : Function.Surjective (homQadProj F) := fun y => by
  refine ⟨(homQadGroupMap F).symm (homQhnSection (homOhcNumberField F)
    (hom_rmj_abs_number_field F) (homQacFamily F y)), (homQacFamily F).injective ?_⟩
  rw [hom_qad_family_proj, MulEquiv.apply_symm_apply, hom_qhn_section_act]

/-- **The adelic quotient.** SL₂(𝔸_F) → U(𝔸_F) is surjective, continuous and open. So U(𝔸_F) has the
quotient topology, and by `hom_qad_fiber` it is the space of the orbits of 𝔸_Fˣ. -/
theorem hom_qad_quotient : IsOpenQuotientMap (homQadProj F) := by
  letI : MulAction (HomQadGroup F)ᵐᵒᵖ (HomQsoPt (HomQsoAdele F)) :=
    inferInstanceAs (MulAction (SpecialLinearGroup (Fin 2) (HomQsoAdele F))ᵐᵒᵖ
      (HomQsoPt (HomQsoAdele F)))
  have he : Topology.IsClosedEmbedding (fun M : HomQsoPt (HomQsoAdele F) =>
      (M.1 : Matrix (Fin 2) (Fin 2) (HomQsoAdele F))) := by
    refine ⟨⟨⟨rfl⟩, Subtype.val_injective⟩, ?_⟩
    have h : range (fun M : HomQsoPt (HomQsoAdele F) => (M.1 : Matrix (Fin 2) (Fin 2) _)) =
        {M | M.trace = 1 ∧ M.det = 0} := Subtype.range_val
    rw [h]
    exact (isClosed_eq continuous_id.matrix_trace continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  haveI : LocallyCompactSpace (HomQsoPt (HomQsoAdele F)) := he.locallyCompactSpace
  haveI : T2Space (HomQsoPt (HomQsoAdele F)) := he.isEmbedding.t2Space
  have ho (g : HomQadGroup F) : op g • homQsoBase (HomQsoAdele F) = homQsoOrb g := rfl
  have hs (M : HomQsoPt (HomQsoAdele F)) : ∃ g : HomQadGroup F, homQsoOrb g = M := by
    obtain ⟨g, hg⟩ := hom_qad_surjective F (homQacAffine (algebraMap F (HomQsoAdele F)) M)
    rw [hom_qad_proj] at hg
    exact ⟨g, (homQacAffine _).injective hg⟩
  haveI : MulAction.IsPretransitive (HomQadGroup F)ᵐᵒᵖ (HomQsoPt (HomQsoAdele F)) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨g, rfl⟩ := hs x
    obtain ⟨h, rfl⟩ := hs y
    refine ⟨op (g⁻¹ * h), ?_⟩
    show op (g⁻¹ * h) • op g • homQsoBase (HomQsoAdele F) = op h • homQsoBase (HomQsoAdele F)
    rw [smul_smul, ← op_mul, mul_inv_cancel_left]
  have hv : Continuous fun M : HomQsoPt (HomQsoAdele F) =>
      (M.1 : Matrix (Fin 2) (Fin 2) (HomQsoAdele F)) := he.continuous
  have hg := (hom_qad_group_embedding F).continuous
  haveI : ContinuousSMul (HomQadGroup F)ᵐᵒᵖ (HomQsoPt (HomQsoAdele F)) := by
    refine ⟨he.isInducing.continuous_iff.mpr ?_⟩
    have h1 : Continuous fun p : (HomQadGroup F)ᵐᵒᵖ × HomQsoPt (HomQsoAdele F) =>
        p.1.unop.1.adjugate * p.2.1 * p.1.unop.1 :=
      ((hg.comp (continuous_unop.comp continuous_fst)).matrix_adjugate.matrix_mul
        (hv.comp continuous_snd)).matrix_mul (hg.comp (continuous_unop.comp continuous_fst))
    exact h1
  haveI : SigmaCompactSpace (HomQadGroup F)ᵐᵒᵖ := by
    refine isSigmaCompact_univ_iff.mp ?_
    have h1 := isSigmaCompact_range (continuous_op (M := HomQadGroup F))
    rwa [op_surjective.range_eq] at h1
  have h2 : homQadProj F = homQacAffine (algebraMap F (HomQsoAdele F)) ∘
      (fun g : (HomQadGroup F)ᵐᵒᵖ => g • homQsoBase (HomQsoAdele F)) ∘ op :=
    funext fun g => hom_qad_proj F g
  refine ⟨hom_qad_surjective F, ?_, ?_⟩
  · rw [h2]
    exact (homQacAffine _).continuous.comp
      ((continuous_id.smul continuous_const).comp continuous_op)
  · rw [h2]
    exact (homQacAffine _).isOpenMap.comp
      ((isOpenMap_smul_of_sigmaCompact _).comp opHomeomorph.isOpenMap)

end Quotient

/-! ### The Borel structures -/

/-- A bijection that induces the σ-algebra is an equivalence of measurable spaces. -/
def homQadEquiv {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β] (e : α ≃ β)
    (h : mα = mβ.comap e) : α ≃ᵐ β where
  toEquiv := e
  measurable_toFun := measurable_iff_comap_le.mpr h.ge
  measurable_invFun := by
    subst h
    rintro _ ⟨t, ht, rfl⟩
    have h1 : e.symm ⁻¹' (e ⁻¹' t) = t := by ext x; simp
    exact (congrArg MeasurableSet h1).mpr ht

section Borel

variable (F : Type u) [Field F] [NumberField F]

/-- An element of 𝔸_F with an inverse has absolute value one at almost all places. -/
theorem hom_qad_idele (t : (HomQsoAdele F)ˣ) :
    ∀ᶠ v in cofinite, Units.map (homQsoEv F v).toMonoidHom t ∈
      homQhnUnits (HomOhcCompletion F) v := by
  filter_upwards [hom_qso_adele_integral F (t : HomQsoAdele F),
    hom_qso_adele_integral F ((t⁻¹ : (HomQsoAdele F)ˣ) : HomQsoAdele F)] with v h1 h2
  rw [show (homOhcNumberField F).abs v = homLmjAbs from
    MonoidWithZeroHom.ext (hom_rmj_abs_number_field F v)] at h1 h2
  show homLmjAbs (homQsoEv F v (t : HomQsoAdele F)) = 1
  refine le_antisymm h1 ?_
  have h3 : homQsoEv F v (t : HomQsoAdele F) *
      homQsoEv F v ((t⁻¹ : (HomQsoAdele F)ˣ) : HomQsoAdele F) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h4 : homLmjAbs (homQsoEv F v (t : HomQsoAdele F)) *
      homLmjAbs (homQsoEv F v ((t⁻¹ : (HomQsoAdele F)ˣ) : HomQsoAdele F)) = 1 := by
    rw [← map_mul, h3, map_one]
  by_contra h5
  refine absurd h4 (ne_of_lt ?_)
  exact (mul_le_of_le_one_right (hom_lmj_abs_nonneg _) h2).trans_lt (not_le.mp h5)

/-- The identification of the ideles 𝔸_Fˣ with the families of #51. -/
def homQadTorusMap : HomQadTorus F ≃* homQhnIdeles (HomOhcCompletion F) :=
  MulEquiv.ofBijective ((Pi.monoidHom fun v => Units.map (homQsoEv F v).toMonoidHom).codRestrict
    (homQhnIdeles (HomOhcCompletion F)) (hom_qad_idele F)) (by
    constructor
    · intro s t e
      refine Units.ext (hom_qso_adele_ext F fun v => ?_)
      exact congrArg Units.val (congrFun (congrArg Subtype.val e) v)
    · intro t
      have hp : (homOhcNumberField F).abs = fun v => homLmjAbs := funext fun v =>
        MonoidWithZeroHom.ext (hom_rmj_abs_number_field F v)
      have h1 : ∀ᶠ v in cofinite, (homOhcNumberField F).abs v (t.1 v).1 ≤ 1 :=
        (show ∀ᶠ v in cofinite, t.1 v ∈ homQhnUnits (HomOhcCompletion F) v from t.2).mono
          fun v h => by rw [hp]; exact le_of_eq h
      have h2 : ∀ᶠ v in cofinite, (homOhcNumberField F).abs v ((t⁻¹).1 v).1 ≤ 1 :=
        (show ∀ᶠ v in cofinite, (t⁻¹).1 v ∈ homQhnUnits (HomOhcCompletion F) v from
          (t⁻¹).2).mono fun v h => by rw [hp]; exact le_of_eq h
      have h3 : homQsoMkAdele F _ h1 * homQsoMkAdele F _ h2 = 1 :=
        hom_qso_adele_ext F fun v => by
          rw [map_mul, hom_qso_mk_ev, hom_qso_mk_ev, map_one]
          exact Units.mul_inv (t.1 v)
      refine ⟨⟨_, _, h3, (mul_comm _ _).trans h3⟩, Subtype.ext (funext fun v => Units.ext ?_)⟩
      exact hom_qso_mk_ev F _ h1 v)

theorem hom_qad_torus_map (t : HomQadTorus F) (v) :
    (homQadTorusMap F t).1 v = Units.map (homQsoEv F v).toMonoidHom t := rfl

/-- The two embeddings of the torus agree. -/
theorem hom_qad_map_torus (t : HomQadTorus F) : homQadGroupMap F (homQadTorus F t) =
    homQhnTorusMap (homOhcNumberField F) (hom_rmj_abs_number_field F) (homQadTorusMap F t) :=
  Subtype.ext (funext fun v => hom_qso_torus_map (homQsoEv F v) t)

variable [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

/-- The Borel σ-algebra of a space with the topology of four entries in 𝔸_F is generated by the
local components of the entries. -/
theorem hom_qad_borel_entries {X : Type*} (f : X → Matrix (Fin 2) (Fin 2) (HomQsoAdele F)) :
    @borel X (.induced f inferInstance) = ⨆ i : Fin 2, ⨆ j : Fin 2, ⨆ v, MeasurableSpace.comap
      (fun x => homQsoEv F v (f x i j)) inferInstance := by
  letI mA : MeasurableSpace (HomQsoAdele F) := borel _
  haveI : BorelSpace (HomQsoAdele F) := ⟨rfl⟩
  have h1 : borel (Fin 2 → Fin 2 → HomQsoAdele F) = MeasurableSpace.pi :=
    BorelSpace.measurable_eq.symm
  refine borel_comap.trans ((congrArg (MeasurableSpace.comap f) h1).trans ?_)
  have h3 : mA = _ := hom_qso_adele_borel F
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_congr fun i => iSup_congr fun j => ?_
  rw [h3]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

/-- The Borel σ-algebra of SL₂(𝔸_F) is the σ-algebra of #51. -/
theorem hom_qad_group_borel : (inferInstance : MeasurableSpace (HomQadGroup F)) =
    (inferInstance : MeasurableSpace (homOhcAdelicGroup (homOhcNumberField F))).comap
      (homQadGroupMap F) := by
  have h4 : (inferInstance : MeasurableSpace (homOhcAdelicGroup (homOhcNumberField F))).comap
      (homQadGroupMap F) = ⨆ v, ⨆ i : Fin 2, ⨆ j : Fin 2, MeasurableSpace.comap
        (fun g : HomQadGroup F => homQsoEv F v (g.1 i j)) inferInstance := by
    show MeasurableSpace.comap _ (MeasurableSpace.comap Subtype.val
      (⨆ v, MeasurableSpace.comap _ (MeasurableSpace.comap _
        (⨆ i, MeasurableSpace.comap _ (⨆ j, MeasurableSpace.comap _ _))))) = _
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  rw [h4]
  refine (hom_qad_borel_entries F (fun g : HomQadGroup F => g.1)).trans ?_
  exact (iSup_congr fun i => iSup_comm).trans iSup_comm

/-- The Borel σ-algebra of the idele topology is the σ-algebra of #51. -/
theorem hom_qad_torus_borel : (inferInstance : MeasurableSpace (HomQadTorus F)) =
    (inferInstance : MeasurableSpace (homQhnIdeles (HomOhcCompletion F))).comap
      (homQadTorusMap F) := by
  haveI : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  have h1 : (inferInstance : MeasurableSpace (HomQadTorus F)) =
      (inferInstance : MeasurableSpace (HomQadGroup F)).comap (homQadTorus F) := by
    refine Eq.trans ?_ (borel_comap (f := homQadTorus F))
    exact congrArg (@borel _) (hom_qad_torus_embedding F).isInducing.eq_induced
  have h2 := (hom_qhn_torus_map_embedding (homOhcNumberField F)
    (hom_rmj_abs_number_field F)).comap_eq
  rw [h1, hom_qad_group_borel, ← h2, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  congr 1
  exact funext fun t => hom_qad_map_torus F t

/-- The Borel σ-algebra of the topology of evaluation on the regular functions. -/
@[reducible] def homQadBorel {k R : Type u} [Field k] [CommRing R] [TopologicalSpace R]
    (φ : k →+* R) : MeasurableSpace (HomQacPoints φ) := borel _

attribute [local instance] homQadBorel

/-- The Borel σ-algebra of U(𝔸_F), for the topology of #94 on the morphisms Spec 𝔸_F → U, is the
σ-algebra of #51. -/
theorem hom_qad_points_borel : homQadBorel (algebraMap F (HomQsoAdele F)) =
    (homRmjAdelicMeasurable (homOhcNumberField F)).comap (homQacFamily F) := by
  have h1 : homQadBorel (algebraMap F (HomQsoAdele F)) =
      (@borel (HomQsoPt (HomQsoAdele F)) (homQsoTop _)).comap
        (homQacAffine (algebraMap F (HomQsoAdele F))).symm := by
    refine Eq.trans ?_ borel_comap
    exact congrArg (@borel _) (homQacAffine _).symm.isInducing.eq_induced
  rw [h1, hom_qso_adelic_borel, MeasurableSpace.comap_comp]
  rfl

/-- The Borel σ-algebra of U(F_v). -/
theorem hom_qad_local_borel (v : HomQacPlace F) : homQadBorel ((homOhcNumberField F).emb v) =
    (homRmjQuadricMeasurable (K := HomOhcCompletion F v)).comap (homQacLocalMap F v).symm := by
  rw [← hom_qso_local_borel]
  refine Eq.trans ?_ borel_comap
  exact congrArg (@borel _) (homQacAffine ((homOhcNumberField F).emb v)).symm.isInducing.eq_induced

def homQadGroupEquiv : HomQadGroup F ≃ᵐ homOhcAdelicGroup (homOhcNumberField F) :=
  homQadEquiv (homQadGroupMap F).toEquiv (hom_qad_group_borel F)

def homQadTorusEquiv : HomQadTorus F ≃ᵐ homQhnIdeles (HomOhcCompletion F) :=
  homQadEquiv (homQadTorusMap F).toEquiv (hom_qad_torus_borel F)

def homQadPointEquiv : HomQacAdele F ≃ᵐ HomOhcAdelicQuadric (homOhcNumberField F) :=
  homQadEquiv (homQacFamily F).toEquiv (hom_qad_points_borel F)

def homQadLocalEquiv (v : HomQacPlace F) :
    HomQacLocal F v ≃ᵐ HomOhcQuadric (HomOhcCompletion F v) :=
  homQadEquiv (homQacLocalMap F v).symm (hom_qad_local_borel F v)

end Borel

theorem hom_qad_borel_space {k R : Type u} [Field k] [CommRing R] [TopologicalSpace R]
    (φ : k →+* R) : @BorelSpace (HomQacPoints φ) _ (homQadBorel φ) :=
  @BorelSpace.mk _ _ (homQadBorel φ) rfl

attribute [local instance] homQadBorel hom_qad_borel_space

/-! ### The metric measure at one place -/

section Local

variable (F : Type u) [Field F] [NumberField F] (v : HomQacPlace F)

theorem hom_qad_on {K : Type*} [Field K] (p : K × K) :
    HomQpgOn (1, 1) ![p.1, 1] ![p.2, 1] :=
  ⟨by simp, by simp⟩

/-- The point ([u : 1], [w : 1]) of X(F_v), for X = ℙ¹ × ℙ¹. -/
def homQadPair (p : HomOhcCompletion F v × HomOhcCompletion F v) :
    letI := ((homOhcNumberField F).emb v).toAlgebra
    HomQipOver F (HomOhcCompletion F v) :=
  letI := ((homOhcNumberField F).emb v).toAlgebra
  ⟨homQsmPoint F (hom_qad_on p), hom_qsm_base F (hom_qad_on p)⟩

/-- The intrinsic norm ‖∂_u ∧ ∂_w‖ of −K_X at the point ([u : 1], [w : 1]). The vector ∂_u ∧ ∂_w is
the element of the fiber of the anticanonical sheaf with the coordinate 1 in the dual frame of
du ∧ dw. -/
def homQadFrameNorm (p : HomOhcCompletion F v × HomOhcCompletion F v) : ℝ :=
  letI := ((homOhcNumberField F).emb v).toAlgebra
  homQihMetric F (homQadPair F v p) ((homOhcNumberField F).abs v)
    ((homQihFrame F (hom_qad_on p) rfl).symm 1)

theorem hom_qad_abs : (homOhcNumberField F).abs v = homLmjAbs :=
  MonoidWithZeroHom.ext (hom_rmj_abs_number_field F v)

/-- ‖∂_u ∧ ∂_w‖ = max(|u|, 1)⁻² max(|w|, 1)⁻². -/
theorem hom_qad_frame_norm (p : HomOhcCompletion F v × HomOhcCompletion F v) :
    homQadFrameNorm F v p = (homLmjMax (p.1, 1) ^ 2)⁻¹ * (homLmjMax (p.2, 1) ^ 2)⁻¹ := by
  letI := ((homOhcNumberField F).emb v).toAlgebra
  have h1 : homQadFrameNorm F v p =
      homQcmAnti ((homOhcNumberField F).abs v) (1, 1) ![p.1, 1] ![p.2, 1] 1 := by
    unfold homQadFrameNorm
    rw [hom_qih_metric F (homQadPair F v p) ((homOhcNumberField F).nonneg v) (hom_qad_on p) rfl,
      homQihNorm]
    exact congrArg (homQcmAnti _ _ _ _)
      ((homQihFrame F (hom_qad_on p) rfl).apply_symm_apply 1)
  rw [h1, hom_qad_abs]
  simp only [homQcmAnti, homQcmTop, homQcmWeight, homOhcMax, homLmjMax, cons_val_zero, cons_val_one,
    head_cons, mul_one, map_one, one_mul, one_div, inv_inv, inv_pow, mul_inv, mul_pow]

/-- The point of U(F_v) with the coordinates (u, w), for u ≠ w. -/
def homQadChart (p : HomOhcCompletion F v × HomOhcCompletion F v) : HomQacLocal F v :=
  homQacLocalMap F v (homRmjChart p)

/-- **The coordinates and the section σ.** For u ≠ w the image in X(F_v) of the point with the
coordinates (u, w) is ([u : 1], [w : 1]). There the section σ of #94 is (u − w)² ∂_u ∧ ∂_w, so the
dual form is σ^∨ = (u − w)⁻² du ∧ dw, and ‖∂_u ∧ ∂_w‖ = ‖σ‖ |u − w|⁻². -/
theorem hom_qad_chart {p : HomOhcCompletion F v × HomOhcCompletion F v} (h : p.1 ≠ p.2) :
    letI := ((homOhcNumberField F).emb v).toAlgebra
    homQacAmbient F (homQadChart F v p) = homQadPair F v p ∧
      homQihFrame F (hom_qad_on p) rfl (homQacSigma F (homQadPair F v p)) = (p.1 - p.2) ^ 2 ∧
      homQadFrameNorm F v p = homQacNorm F 1 v (homQadChart F v p) *
        homLmjAbs (((p.1 - p.2) ^ 2)⁻¹) := by
  letI := ((homOhcNumberField F).emb v).toAlgebra
  have hd : homQpgDet ![p.1, 1] ![p.2, 1] = p.1 - p.2 := by simp [homQpgDet]
  have hd0 : homQpgDet ![p.1, 1] ![p.2, 1] ≠ 0 := by rw [hd]; exact sub_ne_zero.mpr h
  have h1 : homRmjChart p = homQpgPoint ![p.1, 1] ![p.2, 1] hd0 := by
    refine Subtype.ext ?_
    rw [hom_rmj_chart_val h]
    show _ = (homQpgDet ![p.1, 1] ![p.2, 1])⁻¹ • _
    rw [hd]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_assoc]
  refine ⟨Subtype.ext ?_, ?_, ?_⟩
  · show (homQacLocalMap F v (homRmjChart p)).val ≫ (homQsoU F).ι = homQsmPoint F (hom_qad_on p)
    rw [h1]
    exact hom_qac_rows F (hom_qad_on p) hd0
  · refine (hom_qac_frame F (homQadPair F v p) (hom_qad_on p) rfl).trans ?_
    simp [homQcmCoeff, homQcmLocal, hd, homQccOrientation, homQccSign]
  · have h2 := (hom_qac_factor F 1 v (homQadChart F v p)).1
    rw [Units.val_one, map_one, map_one, one_mul, hom_qad_abs, homQadChart,
      Equiv.symm_apply_apply] at h2
    letI : MeasurableSpace (HomOhcCompletion F v) := borel _
    haveI : BorelSpace (HomOhcCompletion F v) := ⟨rfl⟩
    have h3 := hom_rmj_max_chart h
    have h4 := (hom_lmj_abs_pos (inv_ne_zero (sub_ne_zero.mpr h))).ne'
    have h5 := ((hom_lmj_max_norm (K := HomOhcCompletion F v)).pos _ (hom_lmj_chart_ne p.1)).ne'
    have h6 := ((hom_lmj_max_norm (K := HomOhcCompletion F v)).pos _ (hom_lmj_chart_ne p.2)).ne'
    rw [hom_qad_frame_norm, homQadChart, h2,
      show homLmjAbs ((p.1 - p.2) ^ 2)⁻¹ = homLmjAbs (p.1 - p.2)⁻¹ ^ 2 by rw [← map_pow, inv_pow],
      show homOhcMatMax homLmjAbs (homRmjChart p).1 = homRmjMax (homRmjChart p) from rfl, h3]
    generalize homLmjAbs (p.1 - p.2)⁻¹ = A at h4 ⊢
    field_simp
    ring

variable [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

/-- **The metric measure dω_{H,v} = ‖∂_u ∧ ∂_w‖ du dw on U(F_v)**, TeX 1191–1197, for the intrinsic
metric of −K_X in #94 and a Haar measure of F_v. U(F_v) is the set of the morphisms Spec F_v → U,
with the Borel σ-algebra of its topology. For a Haar measure μ the diagonal, which
`homRmjChart` sends to z₀ by convention, has measure zero. -/
def homQadMetric (μ : Measure (HomOhcCompletion F v)) : Measure (HomQacLocal F v) :=
  ((μ.prod μ).withDensity fun p => ENNReal.ofReal (homQadFrameNorm F v p)).map (homQadChart F v)

theorem hom_qad_metric (μ : Measure (HomOhcCompletion F v)) :
    homQadMetric F v μ = (homRmjQuadric μ).map (homQadLocalEquiv F v).symm := by
  rw [homQadMetric, homRmjQuadric, Measure.map_map (homQadLocalEquiv F v).symm.measurable
    hom_rmj_chart_measurable]
  simp only [hom_qad_frame_norm]
  rfl

end Local

/-! ### Restricted products of measures -/

section Product

variable {I : Type*} {Y : Type*} [MeasurableSpace Y] {X : I → Type*} [∀ v, MeasurableSpace (X v)]

/-- M is the restricted product of the measures m_v on a space Y with components π_v: Y → X_v, for
the integral sets S_v ⊆ X_v. Outside the finite set T₀ the masses m_v(S_v) are finite and not zero,
with a convergent product. For every finite T ⊇ T₀ the points that are integral outside T have
the measure ∏_{v ∉ T} m_v(S_v) · ∏_{v ∈ T} m_v in the components at T. -/
structure HomQadProduct (π : ∀ v, Y → X v) (S : ∀ v, Set (X v)) (m : ∀ v, Measure (X v))
    (T₀ : Finset I) (M : Measure Y) : Prop where
  mass : ∀ v ∉ T₀, m v (S v) ≠ 0 ∧ m v (S v) ≠ ∞
  multipliable : Multipliable (homQhnTail S m T₀)
  stage : ∀ T, T₀ ⊆ T → (M.restrict {y | ∀ v ∉ T, π v y ∈ S v}).map (fun y (v : T) => π v y) =
    ((∏' v, homQhnTail S m T v : ℝ≥0) : ℝ≥0∞) • Measure.pi fun v : T => m v

/-- Restricted product measures correspond under equivalences of the spaces and the components. -/
theorem hom_qad_product_iff [Countable I] {X' : I → Type*} [∀ v, MeasurableSpace (X' v)]
    {π : ∀ v, Y → X v} {S : ∀ v, Set (X v)} {m : ∀ v, Measure (X v)} {S' : ∀ v, Set (X' v)}
    {m' : ∀ v, Measure (X' v)} {T₀ : Finset I} [∀ v, SigmaFinite (m v)] [∀ v, SigmaFinite (m' v)]
    (hS' : ∀ v, MeasurableSet (S' v)) (e : Y ≃ᵐ HomRmjSpace S') (ε : ∀ v, X' v ≃ᵐ X v)
    (hπ : ∀ v y, π v y = ε v ((e y).1 v)) (hS : ∀ v ∉ T₀, ∀ x, ε v x ∈ S v ↔ x ∈ S' v)
    (hm : ∀ v, m v = (m' v).map (ε v)) (M : Measure Y) :
    HomQadProduct π S m T₀ M ↔ HomQhnProduct S' m' T₀ (M.map e) := by
  classical
  have h1 (v : I) (hv : v ∉ T₀) : m v (S v) = m' v (S' v) := by
    rw [hm, (ε v).map_apply]
    exact congrArg _ (Set.ext fun x => hS v hv x)
  have h2 (T : Finset I) (hT : T₀ ⊆ T) : homQhnTail S m T = homQhnTail S' m' T := by
    funext v
    by_cases h : v ∈ T
    · simp [homQhnTail, h]
    · simp [homQhnTail, h, h1 v fun h' => h (hT h')]
  have h3 (T : Finset I) (hT : T₀ ⊆ T) :
      ((M.restrict {y | ∀ v ∉ T, π v y ∈ S v}).map (fun y (v : T) => π v y) =
        ((∏' v, homQhnTail S m T v : ℝ≥0) : ℝ≥0∞) • Measure.pi fun v : T => m v) ↔
      ((M.map e).restrict (homRmjStage S' T)).map (homRmjProj S' T) =
        ((∏' v, homQhnTail S' m' T v : ℝ≥0) : ℝ≥0∞) • Measure.pi fun v : T => m' v := by
    let E : (∀ v : T, X' v) ≃ᵐ (∀ v : T, X v) := MeasurableEquiv.piCongrRight fun v : T => ε v
    have h4 : {y | ∀ v ∉ T, π v y ∈ S v} = e ⁻¹' homRmjStage S' T := by
      ext y
      refine forall₂_congr fun v hv => ?_
      rw [hπ]
      exact hS v (fun h => hv (hT h)) _
    have h5 : (fun y (v : T) => π v y) = E ∘ homRmjProj S' T ∘ e :=
      funext fun y => funext fun v => hπ v y
    have h6 : MeasurePreserving E (Measure.pi fun v : T => m' v) (Measure.pi fun v : T => m v) :=
      measurePreserving_pi _ _ fun v : T => ⟨(ε v).measurable, (hm v).symm⟩
    have h7 := hom_rmj_stage_measurable hS' T
    have h8 := hom_rmj_proj_measurable (S := S') T
    rw [h4, h5, h2 T hT, ← Measure.map_map E.measurable (h8.comp e.measurable),
      ← Measure.map_map h8 e.measurable, ← Measure.restrict_map e.measurable h7, ← h6.map_eq,
      ← Measure.map_smul]
    exact E.map_measurableEquiv_injective.eq_iff
  constructor
  · intro h
    exact ⟨fun v hv => h1 v hv ▸ h.mass v hv, h2 T₀ subset_rfl ▸ h.multipliable,
      fun T hT => (h3 T hT).mp (h.stage T hT)⟩
  · intro h
    exact ⟨fun v hv => (h1 v hv).symm ▸ h.mass v hv, (h2 T₀ subset_rfl).symm ▸ h.multipliable,
      fun T hT => (h3 T hT).mpr (h.stage T hT)⟩

end Product

/-! ### Invariance and Haar measures -/

section Haar

variable {G H : Type*} [Group G] [MeasurableSpace G] [Group H] [MeasurableSpace H]

theorem hom_qad_pull_right [MeasurableMul G] [MeasurableMul H] (e : G ≃ᵐ H)
    (he : ∀ x y, e (x * y) = e x * e y) (μ : Measure G) (h : (μ.map e).IsMulRightInvariant) :
    μ.IsMulRightInvariant := by
  refine ⟨fun g => e.map_measurableEquiv_injective ?_⟩
  have h1 : (μ.map (· * g)).map e = (μ.map e).map (· * e g) := by
    rw [Measure.map_map e.measurable (measurable_mul_const g),
      Measure.map_map (measurable_mul_const _) e.measurable]
    exact congrArg (fun f => μ.map f) (funext fun x => he x g)
  exact h1.trans (map_mul_right_eq_self _ _)

theorem hom_qad_pull_left [MeasurableMul G] [MeasurableMul H] (e : G ≃ᵐ H)
    (he : ∀ x y, e (x * y) = e x * e y) (μ : Measure G) (h : (μ.map e).IsMulLeftInvariant) :
    μ.IsMulLeftInvariant := by
  refine ⟨fun g => e.map_measurableEquiv_injective ?_⟩
  have h1 : (μ.map (g * ·)).map e = (μ.map e).map (e g * ·) := by
    rw [Measure.map_map e.measurable (measurable_const_mul g),
      Measure.map_map (measurable_const_mul _) e.measurable]
    exact congrArg (fun f => μ.map f) (funext fun x => he g x)
  exact h1.trans (map_mul_left_eq_self _ _)

/-- A right invariant measure that is preserved by the inverse is left invariant. -/
theorem hom_qad_left [MeasurableMul G] [MeasurableInv G] (μ : Measure G) [μ.IsMulRightInvariant]
    (h : μ.map (fun x => x⁻¹) = μ) : μ.IsMulLeftInvariant := by
  refine ⟨fun g => ?_⟩
  have h1 : (fun x : G => g * x) ∘ (fun x => x⁻¹) = (fun x => x⁻¹) ∘ fun x => x * g⁻¹ := by
    funext x; simp
  conv_lhs => rw [← h]
  rw [Measure.map_map (measurable_const_mul g) measurable_inv, h1,
    ← Measure.map_map measurable_inv (measurable_mul_const _), map_mul_right_eq_self, h]

/-- A σ-finite left invariant Borel measure that is not zero is a Haar measure, on a locally compact
group with a countable base. -/
theorem hom_qad_haar_of_left [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G] (μ : Measure G) [SigmaFinite μ]
    [μ.IsMulLeftInvariant] (h0 : μ ≠ 0) : μ.IsHaarMeasure := by
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n, μ (spanningSets μ n) ≠ 0 := by
    by_contra h
    push_neg at h
    refine h0 (Measure.measure_univ_eq_zero.mp ?_)
    rw [← iUnion_spanningSets μ]
    exact measure_iUnion_null h
  have hn' := (measure_spanningSets_lt_top μ n).ne
  have h1 := measure_mul_measure_eq (Measure.haar : Measure G) μ (spanningSets μ n) K hn hn'
  have hK : (Measure.haar : Measure G) K ≠ 0 :=
    (Measure.measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
  have hK' : (Measure.haar : Measure G) K ≠ ∞ := K.isCompact.measure_lt_top.ne
  have h2 : (Measure.haar : Measure G) (spanningSets μ n) * μ K ≠ 0 := by
    rw [h1]; exact mul_ne_zero hn hK
  have h3 : (Measure.haar : Measure G) (spanningSets μ n) * μ K ≠ ∞ := by
    rw [h1]; exact ENNReal.mul_ne_top hn' hK'
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior μ K K.isCompact K.interior_nonempty
    (right_ne_zero_of_mul h2) fun h => h3 ?_
  rw [h, ENNReal.mul_top (left_ne_zero_of_mul h2)]

end Haar

section Inverse

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

omit [ProperSpace K] in
theorem hom_qad_inv_measurable : Measurable fun g : SpecialLinearGroup (Fin 2) K => g⁻¹ := by
  refine hom_lmj_measurable_group fun i j => ?_
  simp only [SpecialLinearGroup.SL2_inv_expl]
  fin_cases i <;> fin_cases j
  exacts [hom_lmj_entry 1 1, (hom_lmj_entry 0 1).neg, (hom_lmj_entry 1 0).neg, hom_lmj_entry 0 0]

/-- The measure of da ∧ db ∧ dd / b is preserved by the inverse. -/
theorem hom_qad_local_inv (μ : Measure K) [μ.IsAddHaarMeasure] :
    MeasurePreserving (fun g : SpecialLinearGroup (Fin 2) K => g⁻¹) (homQhnGroup μ)
      (homQhnGroup μ) := by
  refine ⟨hom_qad_inv_measurable, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_map hf hom_qad_inv_measurable,
    hom_qhn_group_lintegral μ (f := fun g => f g⁻¹) (hf.comp hom_qad_inv_measurable),
    hom_qhn_group_lintegral μ hf]
  have h1 (b : K) : ENNReal.ofReal (homLmjAbs b)⁻¹ *
      ∫⁻ a, ∫⁻ d, f (homQhnEntries (b, a, d))⁻¹ ∂μ ∂μ =
      (fun b => ENNReal.ofReal (homLmjAbs b)⁻¹ * ∫⁻ a, ∫⁻ d, f (homQhnEntries (b, a, d)) ∂μ ∂μ)
        (-b) := by
    by_cases hb : b = 0
    · simp [hb]
    have h2 : homLmjAbs (-b) = homLmjAbs b :=
      hom_ohc_abs_neg hom_lmj_abs_nonneg b
    have h3 (a d : K) : (homQhnEntries (b, a, d))⁻¹ = homQhnEntries (-b, d, a) := by
      have h4 := hom_qhn_entries_val (p := (b, a, d)) hb
      refine Subtype.ext ?_
      rw [SpecialLinearGroup.SL2_inv_expl,
        hom_qhn_entries_val (p := (-b, d, a)) (neg_ne_zero.mpr hb)]
      show !![(homQhnEntries (b, a, d)).1 1 1, -(homQhnEntries (b, a, d)).1 0 1;
        -(homQhnEntries (b, a, d)).1 1 0, (homQhnEntries (b, a, d)).1 0 0] =
          !![d, -b; (d * a - 1) / -b, a]
      rw [h4, div_neg, mul_comm d a]
      rfl
    beta_reduce
    rw [h2]
    congr 1
    simp only [h3]
    have h4 : Measurable fun q : K × K => f (homQhnEntries (-b, q.2, q.1)) :=
      hf.comp (hom_qhn_entries_measurable.comp
        (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
    exact lintegral_lintegral_swap h4.aemeasurable
  simp only [h1]
  exact lintegral_neg_eq_self (μ := μ) fun b =>
    ENNReal.ofReal (homLmjAbs b)⁻¹ * ∫⁻ a, ∫⁻ d, f (homQhnEntries (b, a, d)) ∂μ ∂μ

end Inverse

/-! ### The specified measures on the actual spaces -/

section Specified

variable (F : Type u) [Field F] [NumberField F]
  [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

/-- **The measure ν of TeX 1205–1211 on U(𝔸_F)**, ν = ρ ∏_v λ_v⁻¹ dω_{H,v}. U(𝔸_F) is the space of
the morphisms Spec 𝔸_F → U. The components are the restrictions to Spec F_v, the integral sets are
the points of the model Spec A(𝓞_F) at the finite places, and dω_{H,v} is the measure of the
intrinsic metric, formed with the self-dual measure of F_v. -/
def HomQadNu (ρ : ℝ≥0) (ν : Measure (HomQacAdele F)) : Prop :=
  ∃ M : Measure (HomQacAdele F), HomQadProduct (fun v y => homQacComponents F y v) (homQacBox F)
    (fun v => (((homQhnFactor F v)⁻¹ : ℝ≥0) : ℝ≥0∞) • homQadMetric F v (homQhnDual F v))
      (homQhnInfinite F) M ∧ ν = (ρ : ℝ≥0∞) • M

/-- The component t_v ∈ F_vˣ of an idele. -/
def homQadTorusComponent (v : HomQacPlace F) (t : HomQadTorus F) : (HomOhcCompletion F v)ˣ :=
  Units.map (homQsoEv F v).toMonoidHom t

/-- The component g_v ∈ SL₂(F_v) of an element of SL₂(𝔸_F). -/
def homQadGroupComponent (v : HomQacPlace F) (g : HomQadGroup F) :
    SpecialLinearGroup (Fin 2) (HomOhcCompletion F v) :=
  SpecialLinearGroup.map (homQsoEv F v) g

/-- The Haar measure θ = ρ⁻¹ ∏_v λ_v |t|⁻¹dt on the ideles 𝔸_Fˣ = T(𝔸_F). -/
def HomQadTheta (ρ : ℝ≥0) (θ : Measure (HomQadTorus F)) : Prop :=
  ∃ M : Measure (HomQadTorus F), HomQadProduct (homQadTorusComponent F)
    (homQhnUnits (HomOhcCompletion F))
    (fun v => (homQhnFactor F v : ℝ≥0∞) • homQhnTorus (homQhnDual F v)) (homQhnInfinite F) M ∧
      θ = ((ρ⁻¹ : ℝ≥0) : ℝ≥0∞) • M

/-- The measure dg = ∏_v |da ∧ db ∧ dd / b|_v on SL₂(𝔸_F). -/
def HomQadTamagawa (dg : Measure (HomQadGroup F)) : Prop :=
  HomQadProduct (homQadGroupComponent F) (homRmjUnit (homOhcNumberField F))
    (fun v => homQhnGroup (homQhnDual F v)) (homQhnInfinite F) dg

theorem hom_qad_map_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β)
    (c : ℝ≥0∞) (P : Measure β → Prop) (N : Measure α) :
    (∃ M : Measure α, P (M.map e) ∧ N = c • M) ↔ ∃ M, P M ∧ N.map e = c • M := by
  constructor
  · rintro ⟨M, h, rfl⟩
    exact ⟨_, h, Measure.map_smul _ _ _⟩
  · rintro ⟨M, h, h'⟩
    refine ⟨M.map e.symm, by rwa [e.map_map_symm], e.map_measurableEquiv_injective ?_⟩
    show N.map e = (c • M.map e.symm).map e
    rw [Measure.map_smul, e.map_map_symm, h']

theorem hom_qad_nu_iff {ρ : ℝ≥0} (ν : Measure (HomQacAdele F)) :
    HomQadNu F ρ ν ↔ HomQhnNu F ρ (ν.map (homQadPointEquiv F)) := by
  haveI (v) : IsFiniteMeasure (homQadMetric F v (homQhnDual F v)) := by
    rw [hom_qad_metric]; infer_instance
  haveI (v) : SigmaFinite
      ((((homQhnFactor F v)⁻¹ : ℝ≥0) : ℝ≥0∞) • homQadMetric F v (homQhnDual F v)) :=
    inferInstanceAs (SigmaFinite ((homQhnFactor F v)⁻¹ • homQadMetric F v (homQhnDual F v)))
  refine Iff.trans (exists_congr fun M => and_congr_left' ?_)
    (hom_qad_map_smul (homQadPointEquiv F) _
    (HomQhnProduct (homRmjIntegral (homOhcNumberField F)) _ (homQhnInfinite F)) ν)
  refine hom_qad_product_iff (S' := homRmjIntegral (homOhcNumberField F))
    (hom_qhn_sets_measurable F).1 (homQadPointEquiv F) (fun v => (homQadLocalEquiv F v).symm)
    (fun v y => rfl) ?_ (fun v => ?_) M
  · rintro (w | w) hv x
    · exact absurd ((hom_qhn_infinite_mem F _).mpr ⟨w, rfl⟩) hv
    · exact hom_qso_integral_place F w x
  · rw [Measure.map_smul, hom_qad_metric]

theorem hom_qad_theta_iff {ρ : ℝ≥0} (θ : Measure (HomQadTorus F)) :
    HomQadTheta F ρ θ ↔ HomQhnTorusHaar F ρ (θ.map (homQadTorusEquiv F)) := by
  refine Iff.trans (exists_congr fun M => and_congr_left' ?_)
    (hom_qad_map_smul (homQadTorusEquiv F) _
    (HomQhnProduct (homQhnUnits (HomOhcCompletion F)) _ (homQhnInfinite F)) θ)
  exact hom_qad_product_iff (S' := homQhnUnits (HomOhcCompletion F))
    (m' := fun v => (homQhnFactor F v : ℝ≥0∞) • homQhnTorus (homQhnDual F v))
    (hom_qhn_sets_measurable F).2.1 (homQadTorusEquiv F) (fun _ => MeasurableEquiv.refl _)
    (fun _ _ => rfl) (fun _ _ _ => Iff.rfl) (fun _ => Measure.map_id.symm) M

theorem hom_qad_tamagawa_iff (dg : Measure (HomQadGroup F)) :
    HomQadTamagawa F dg ↔ HomQhnTamagawa F (dg.map (homQadGroupEquiv F)) :=
  hom_qad_product_iff (S' := homRmjUnit (homOhcNumberField F))
    (m' := fun v => homQhnGroup (homQhnDual F v))
    (hom_qhn_sets_measurable F).2.2 (homQadGroupEquiv F) (fun _ => MeasurableEquiv.refl _)
    (fun _ _ => rfl) (fun _ _ _ => Iff.rfl) (fun _ => Measure.map_id.symm) dg

theorem hom_qad_unique {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β)
    {P : Measure α → Prop} {Q : Measure β → Prop} (h : ∀ M, P M ↔ Q (M.map e)) (hQ : ∃! M, Q M) :
    ∃! M, P M := by
  obtain ⟨M, hM, hu⟩ := hQ
  refine ⟨M.map e.symm, (h _).mpr (by rwa [e.map_map_symm]), fun N hN => ?_⟩
  refine e.map_measurableEquiv_injective ?_
  show N.map e = (M.map e.symm).map e
  rw [e.map_map_symm]
  exact hu _ ((h N).mp hN)

/-- **Existence and uniqueness** of ν on U(𝔸_F), θ on 𝔸_Fˣ and dg on SL₂(𝔸_F), for every ρ. -/
theorem hom_qad_specified (ρ : ℝ≥0) :
    (∃! ν, HomQadNu F ρ ν) ∧ (∃! θ, HomQadTheta F ρ θ) ∧ ∃! dg, HomQadTamagawa F dg :=
  ⟨hom_qad_unique _ (hom_qad_nu_iff F) (hom_qhn_specified F ρ).1,
    hom_qad_unique _ (hom_qad_theta_iff F) (hom_qhn_specified F ρ).2.1,
    hom_qad_unique _ (hom_qad_tamagawa_iff F) (hom_qhn_specified F ρ).2.2⟩

variable {F}

theorem hom_qad_sigma {ρ : ℝ≥0} {ν : Measure (HomQacAdele F)} {θ : Measure (HomQadTorus F)}
    {dg : Measure (HomQadGroup F)} (hν : HomQadNu F ρ ν) (hθ : HomQadTheta F ρ θ)
    (hg : HomQadTamagawa F dg) : SigmaFinite ν ∧ SigmaFinite θ ∧ SigmaFinite dg := by
  obtain ⟨h1, h2, h3⟩ := hom_qhn_sigma ((hom_qad_nu_iff F ν).mp hν) ((hom_qad_theta_iff F θ).mp hθ)
    ((hom_qad_tamagawa_iff F dg).mp hg)
  refine ⟨?_, ?_, ?_⟩
  · rw [← (homQadPointEquiv F).map_symm_map (μ := ν)]
    exact (homQadPointEquiv F).symm.sigmaFinite_map
  · rw [← (homQadTorusEquiv F).map_symm_map (μ := θ)]
    exact (homQadTorusEquiv F).symm.sigmaFinite_map
  · rw [← (homQadGroupEquiv F).map_symm_map (μ := dg)]
    exact (homQadGroupEquiv F).symm.sigmaFinite_map

/-- **dg is a Haar measure on the topological group SL₂(𝔸_F)**, left and right invariant. It is
finite on compact sets and positive on open sets. -/
theorem hom_qad_tamagawa_haar {dg : Measure (HomQadGroup F)} (hg : HomQadTamagawa F dg) :
    dg.IsHaarMeasure ∧ dg.IsMulRightInvariant := by
  obtain ⟨⟨ν, hν, -⟩, ⟨θ, hθ, -⟩, -⟩ := hom_qad_specified F 1
  haveI := (hom_qad_sigma hν hθ hg).2.2
  have h1 := (hom_qad_tamagawa_iff F dg).mp hg
  have hm (x y : HomQadGroup F) : homQadGroupEquiv F (x * y) =
      homQadGroupEquiv F x * homQadGroupEquiv F y := map_mul (homQadGroupMap F) x y
  haveI := hom_rhd_subgroup_mul (homOhcAdelicGroup (homOhcNumberField F))
  haveI := hom_rhd_subgroup_inv (homOhcAdelicGroup (homOhcNumberField F))
  haveI h2 := (hom_qhn_invariant ((hom_qad_theta_iff F θ).mp hθ) h1).2
  have hτ : Measurable fun x : homOhcAdelicGroup (homOhcNumberField F) => x⁻¹ := measurable_inv
  have h3 : (dg.map (homQadGroupEquiv F)).map (fun x => x⁻¹) = dg.map (homQadGroupEquiv F) := by
    refine hom_qhn_product_map (S := homRmjUnit (homOhcNumberField F))
      (hom_qhn_sets_measurable F).2.2 h1 hτ
      (t := fun v y => y⁻¹)
      (fun v => hom_qad_local_inv (homQhnDual F v)) (fun _ _ => rfl) ∅ fun v _ y => ?_
    have h0 := (homOhcNumberField F).nonneg v
    refine ⟨fun h => ?_, fun h => hom_ohc_integral_inv h0 h⟩
    have h4 := hom_ohc_integral_inv h0 h
    rwa [inv_inv] at h4
  haveI := hom_qad_pull_left (homQadGroupEquiv F) hm dg (hom_qad_left _ h3)
  refine ⟨hom_qad_haar_of_left dg fun h => ?_, hom_qad_pull_right (homQadGroupEquiv F) hm dg h2⟩
  exact (hom_qhn_test_volume h1).2.1 (by rw [h, Measure.map_zero]; rfl)

/-- **θ is a Haar measure on the topological group 𝔸_Fˣ.** -/
theorem hom_qad_theta_haar {ρ : ℝ≥0} (hρ : ρ ≠ 0) {θ : Measure (HomQadTorus F)}
    (hθ : HomQadTheta F ρ θ) : θ.IsHaarMeasure := by
  obtain ⟨⟨ν, hν, -⟩, -, ⟨dg, hg, -⟩⟩ := hom_qad_specified F ρ
  haveI := (hom_qad_sigma hν hθ hg).2.1
  have h1 := (hom_qad_tamagawa_iff F dg).mp hg
  have h2 := (hom_qad_theta_iff F θ).mp hθ
  haveI := hom_rhd_subgroup_mul (homQhnIdeles (HomOhcCompletion F))
  haveI h3 := hom_qad_pull_right (homQadTorusEquiv F)
    (fun x y => map_mul (homQadTorusMap F) x y) θ (hom_qhn_invariant h2 h1).1
  haveI : θ.IsMulLeftInvariant := ⟨fun g => by
    simpa only [mul_comm] using map_mul_right_eq_self θ g⟩
  refine hom_qad_haar_of_left θ fun h => ?_
  obtain ⟨d, hd, hLd, hda⟩ := hom_qhn_scaling F
  obtain ⟨-, -, h4, h5⟩ := hom_qhn_right_haar hρ ((hom_qad_nu_iff F ν).mp hν) h2 h1 hd hLd hda
  refine (hom_qhn_test_volume h1).2.1 ?_
  rw [h5, homRhdMeasure, h4, h, Measure.map_zero]
  simp

end Specified

/-! ### Equation (13.5) on the actual split orbit -/

section Main

variable (F : Type u) [Field F] [NumberField F]

/-- **The density.** The height ∏_v ‖cσ‖_v⁻¹ of the intrinsic metric at the image of g is
exp(κ(λ(g))), for the coordinates λ(g) = (u, a) of the heights and κ = −K_X = 2D. Here the exponent
is by definition 2u(z₀·g) (`homQhnExponent`, `homRmjCanonical`). It is h_z(g) of the manuscript,
since σ is invariant under SL₂ (`hom_qah_invariant`). The sign is +. -/
theorem hom_qad_density (c : Fˣ) (g : HomQadGroup F) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (b : V ≃L[ℝ] (Unit ⊕ Unit → ℝ)) :
    homQacHeight F c (homQadProj F g) =
      Real.exp (homQhnExponent (homOhcNumberField F) (homQadGroupMap F g)) ∧
    homQacHeight F c (homQadProj F g) = Real.exp (homRmjCanonical b
      (homQohCoord (homOhcNumberField F) b (homQadGroupMap F g))) := by
  haveI : Nonempty (InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)) :=
    (inferInstance : Nonempty (InfinitePlace F)).map Sum.inl
  have h1 : homQacHeight F c (homQadProj F g) =
      Real.exp (homQhnExponent (homOhcNumberField F) (homQadGroupMap F g)) := by
    rw [((hom_qac_number_field F c).2 _).2, hom_qad_family_proj]
    rfl
  exact ⟨h1, by rw [h1, hom_rmj_exponent]; rfl⟩

/-- A section of SL₂(𝔸_F) → U(𝔸_F). -/
def homQadSection (y : HomQacAdele F) : HomQadGroup F :=
  (homQadGroupMap F).symm (homQhnSection (homOhcNumberField F)
    (hom_rmj_abs_number_field F) (homQacFamily F y))

theorem hom_qad_section (y : HomQacAdele F) : homQadProj F (homQadSection F y) = y := by
  refine (homQacFamily F).injective ?_
  rw [hom_qad_family_proj, homQadSection, MulEquiv.apply_symm_apply, hom_qhn_section_act]

/-- The principal ideles, Fˣ → 𝔸_Fˣ. -/
def homQadPrincipal : Fˣ →* HomQadTorus F :=
  (Units.map (algebraMap F (HomQsoAdele F)).toMonoidHom : Fˣ →* (HomQsoAdele F)ˣ)

/-- The rational torus T(F) = Fˣ in the ideles. -/
def homQadRational : Subgroup (HomQadTorus F) := (homQadPrincipal F).range

/-- The stabilizer T(F) of the point z₀ in SL₂(F), as a subgroup of SL₂(𝔸_F). -/
def homQadGamma : Subgroup (HomQadGroup F) := (homQadRational F).map (homQadTorus F)

instance homQadRationalCountable : Countable (homQadRational F) :=
  (MonoidHom.rangeRestrict_surjective _).countable

instance homQadGammaCountable : Countable (homQadGamma F) :=
  ((homQadRational F).equivMapOfInjective (homQadTorus F)
    (hom_qad_torus_embedding F).injective).surjective.countable

/-- log |t| = ∑_v log |t_v|_v for an idele t. -/
def homQadLog (t : HomQadTorus F) : ℝ := (homQhnLog (HomOhcCompletion F) (homQadTorusMap F t)).toAdd

variable [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

theorem hom_qad_section_measurable : Measurable (homQadSection F) :=
  (homQadGroupEquiv F).symm.measurable.comp ((hom_qhn_section_measurable (homOhcNumberField F)
    (hom_rmj_abs_number_field F)).comp (homQadPointEquiv F).measurable)

variable {F}
variable {ρ : ℝ≥0} {ν : Measure (HomQacAdele F)} {θ : Measure (HomQadTorus F)}
  {dg : Measure (HomQadGroup F)}

theorem hom_qad_disintegration_section (hρ : ρ ≠ 0) (hν : HomQadNu F ρ ν) (hθ : HomQadTheta F ρ θ)
    (hg : HomQadTamagawa F dg) (c : Fˣ) {f : HomQadGroup F → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂dg = ∫⁻ y, ENNReal.ofReal (homQacHeight F c y) *
      ∫⁻ t, f (homQadTorus F t * homQadSection F y) ∂θ ∂ν := by
  haveI : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  have hPl : HomRmjModuli (homOhcNumberField F) := hom_rmj_abs_number_field F
  obtain ⟨n1, n2, n3⟩ := hom_qad_sigma hν hθ hg
  have hν' := (hom_qad_nu_iff F ν).mp hν
  have hθ' := (hom_qad_theta_iff F θ).mp hθ
  have hg' := (hom_qad_tamagawa_iff F dg).mp hg
  obtain ⟨m1, m2, m3⟩ := hom_qhn_sigma hν' hθ' hg'
  obtain ⟨d, hd, hLd, hda⟩ := hom_qhn_scaling F
  obtain ⟨k1, -, k3, k4⟩ := hom_qhn_right_haar hρ hν' hθ' hg' hd hLd hda
  haveI := hom_rhd_subgroup_mul (homOhcAdelicGroup (homOhcNumberField F))
  haveI := hom_rhd_subgroup_inv (homOhcAdelicGroup (homOhcNumberField F))
  haveI := hom_rhd_subgroup_mul (homQhnIdeles (HomOhcCompletion F))
  have h1 := (hom_rhd_measure_lintegral (homQhnTorusMap (homOhcNumberField F) hPl)
    (hom_qhn_torus_map_measurable (homOhcNumberField F) hPl)
    (hom_qhn_section_measurable (homOhcNumberField F) hPl)
    (L := homQhnLog (HomOhcCompletion F)) (d := d)
    (hom_qhn_exponent_measurable (homOhcNumberField F) hPl) (ν.map (homQadPointEquiv F)) volume
    (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd (θ.map (homQadTorusEquiv F)))
    (hf.comp (homQadGroupEquiv F).symm.measurable)).2
  rw [← k4, k3, lintegral_map_equiv, lintegral_map_equiv] at h1
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] at h1
  refine h1.trans (lintegral_congr fun y => ?_)
  rw [lintegral_map_equiv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  have h2 : homQhnTorusMap (homOhcNumberField F) hPl (homQadTorusEquiv F t) *
      homQhnSection (homOhcNumberField F) hPl (homQadPointEquiv F y) =
        homQadGroupMap F (homQadTorus F t * homQadSection F y) := by
    rw [map_mul, hom_qad_map_torus, homQadSection, MulEquiv.apply_symm_apply]
    rfl
  have h3 : homQadProj F (homQadTorus F t * homQadSection F y) = y := by
    rw [← hom_qad_section F y]
    exact (hom_qad_fiber F _ _).mpr ⟨t, by rw [hom_qad_section], fun s hs =>
      (hom_qad_torus_embedding F).injective (mul_right_cancel (by rw [hs, hom_qad_section]))⟩
  have h4 := ((hom_qac_number_field F c).2 (homQadProj F (homQadTorus F t * homQadSection F y))).2
  rw [hom_qad_family_proj, h3] at h4
  rw [h2, h4]
  congr 1
  exact congrArg f ((homQadGroupMap F).symm_apply_apply _)

/-- **Equation (13.5) for the split orbit U = (ℙ¹ × ℙ¹) \ Δ = T\SL₂ over a number field F.**

Here dg = ∏_v |da ∧ db ∧ dd / b|_v is the measure on SL₂(𝔸_F), ν = ρ ∏_v λ_v⁻¹ dω_{H,v} the measure
on U(𝔸_F) of the intrinsic metric of −K_X, and θ = ρ⁻¹ ∏_v λ_v |t|⁻¹dt the Haar measure of
T(𝔸_F) = 𝔸_Fˣ. For every measurable f ≥ 0 and every choice of g_y ∈ SL₂(𝔸_F) over y ∈ U(𝔸_F),

∫ f(g) dg = ∫ H(y) ∫ f(ι(t) g_y) dθ(t) dν(y),

where H(y) is the height of the intrinsic metric. By `hom_qad_density` H(y) = exp(h_z(g)) at every
g over y. No constant is left, and no measurability of y ↦ g_y is needed. -/
theorem hom_qad_disintegration (hρ : ρ ≠ 0) (hν : HomQadNu F ρ ν) (hθ : HomQadTheta F ρ θ)
    (hg : HomQadTamagawa F dg) (c : Fˣ) {σ : HomQacAdele F → HomQadGroup F}
    (hσ : ∀ y, homQadProj F (σ y) = y) {f : HomQadGroup F → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂dg = ∫⁻ y, ENNReal.ofReal (homQacHeight F c y) *
      ∫⁻ t, f (homQadTorus F t * σ y) ∂θ ∂ν := by
  haveI := hom_qad_theta_haar hρ hθ
  rw [hom_qad_disintegration_section hρ hν hθ hg c hf]
  refine lintegral_congr fun y => congrArg _ ?_
  obtain ⟨s, hs, -⟩ := (hom_qad_fiber F (homQadSection F y) (σ y)).mp
    ((hσ y).trans (hom_qad_section F y).symm)
  have h1 := lintegral_mul_left_eq_self (μ := θ)
    (fun t => f (homQadTorus F t * homQadSection F y)) s
  rw [← h1]
  refine lintegral_congr fun t => ?_
  rw [← hs, ← mul_assoc, ← map_mul, mul_comm t s]

/-- The same identity as an equality of measures, for a measurable section σ. -/
theorem hom_qad_measure (hρ : ρ ≠ 0) (hν : HomQadNu F ρ ν) (hθ : HomQadTheta F ρ θ)
    (hg : HomQadTamagawa F dg) (c : Fˣ) {σ : HomQacAdele F → HomQadGroup F} (hσm : Measurable σ)
    (hσ : ∀ y, homQadProj F (σ y) = y) :
    dg = ((ν.prod θ).map fun p => homQadTorus F p.2 * σ p.1).withDensity
      fun g => ENNReal.ofReal (homQacHeight F c (homQadProj F g)) := by
  obtain ⟨n1, n2, -⟩ := hom_qad_sigma hν hθ hg
  have hp : Measurable fun g => ENNReal.ofReal (homQacHeight F c (homQadProj F g)) :=
    ((hom_qac_number_field F c).1.measurable.comp
      (hom_qad_quotient F).continuous.measurable).ennreal_ofReal
  have hm : Measurable fun p : HomQacAdele F × HomQadTorus F => homQadTorus F p.2 * σ p.1 :=
    ((hom_qad_torus_embedding F).continuous.measurable.comp measurable_snd).mul
      (hσm.comp measurable_fst)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [hom_qad_disintegration hρ hν hθ hg c hσ hf, lintegral_withDensity_eq_lintegral_mul _ hp hf]
  refine Eq.trans ?_ (lintegral_map (hp.mul hf) hm).symm
  refine Eq.trans ?_ (lintegral_prod _ ((hp.mul hf).comp hm).aemeasurable).symm
  refine lintegral_congr fun y => ?_
  show _ = ∫⁻ t, ENNReal.ofReal (homQacHeight F c (homQadProj F (homQadTorus F t * σ y))) *
    f (homQadTorus F t * σ y) ∂θ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  have h3 : homQadProj F (homQadTorus F t * σ y) = y := by
    refine ((hom_qad_fiber F (σ y) _).mpr ⟨t, rfl, fun s hs => ?_⟩).trans (hσ y)
    exact (hom_qad_torus_embedding F).injective (mul_right_cancel hs)
  rw [h3]

/-! ### The form modulo the rational points of the stabilizer -/

/-- The idele t with g = ι(t) σ(y), for the section σ above. -/
theorem hom_qad_coordinate (hρ : ρ ≠ 0) (hν : HomQadNu F ρ ν) (hθ : HomQadTheta F ρ θ)
    (hg : HomQadTamagawa F dg) : ∃ q : HomQadGroup F → HomQadTorus F,
      Measure.QuasiMeasurePreserving q dg θ ∧ (∀ s g, q (homQadTorus F s * g) = s * q g) ∧
        ∀ y, q (homQadSection F y) = 1 := by
  have h1 (g : HomQadGroup F) : ∃ t, homQadTorus F t * homQadSection F (homQadProj F g) = g :=
    ((hom_qad_fiber F _ g).mp (hom_qad_section F _).symm).exists
  choose q hq using h1
  have hi := (hom_qad_torus_embedding F).injective
  have h2 (s g) : q (homQadTorus F s * g) = s * q g := by
    refine hi (mul_right_cancel (b := homQadSection F (homQadProj F g)) ?_)
    have h3 : homQadProj F (homQadTorus F s * g) = homQadProj F g :=
      (hom_qad_fiber F _ _).mpr ⟨s, rfl, fun _ hs => hi (mul_right_cancel hs)⟩
    have h4 := hq (homQadTorus F s * g)
    rw [h3] at h4
    rw [h4, map_mul, mul_assoc, hq]
  have h5 (y) : q (homQadSection F y) = 1 := by
    refine hi (mul_right_cancel (b := homQadSection F y) ?_)
    have h6 := hq (homQadSection F y)
    rw [hom_qad_section] at h6
    rw [h6, map_one, one_mul]
  have hqm : Measurable q := by
    refine (hom_qad_torus_embedding F).measurableEmbedding.measurable_comp_iff.mp ?_
    have h6 : homQadTorus F ∘ q = fun g => g * (homQadSection F (homQadProj F g))⁻¹ :=
      funext fun g => eq_mul_inv_of_mul_eq (hq g)
    rw [h6]
    exact measurable_id.mul ((hom_qad_section_measurable F).comp
      (hom_qad_quotient F).continuous.measurable).inv
  refine ⟨q, ⟨hqm, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩, h2, h5⟩
  rw [Measure.map_apply hqm hs, ← lintegral_indicator_one (hqm hs),
    hom_qad_disintegration_section hρ hν hθ hg 1 (measurable_one.indicator (hqm hs))]
  have h6 (y) : ∫⁻ t, (q ⁻¹' s).indicator (1 : HomQadGroup F → ℝ≥0∞)
      (homQadTorus F t * homQadSection F y) ∂θ = 0 := by
    have h7 : (fun t => (q ⁻¹' s).indicator (1 : HomQadGroup F → ℝ≥0∞)
        (homQadTorus F t * homQadSection F y)) = s.indicator 1 := by
      funext t
      have h8 : q (homQadTorus F t * homQadSection F y) = t := by rw [h2, h5, mul_one]
      by_cases h : t ∈ s
      · rw [indicator_of_mem h, indicator_of_mem (by rwa [mem_preimage, h8])]; rfl
      · rw [indicator_of_not_mem h, indicator_of_not_mem (by rwa [mem_preimage, h8])]
    rw [h7, lintegral_indicator_one hs, h0]
  simp only [h6, mul_zero, lintegral_zero]

/-- **Equation (13.5) modulo T(F).** Let D be a measurable fundamental domain for T(F) = Fˣ in the
ideles, and Ω one for T(F) in SL₂(𝔸_F). For every measurable f ≥ 0 on T(F)\SL₂(𝔸_F),

∫_Ω f(g) dg = ∫ H(y) ∫_D f(ι(t) g_y) dθ(t) dν(y).

So d_r h in (13.5) is the measure given by θ on T(F)\T(𝔸_F). Its mass is the next theorem. -/
theorem hom_qad_disintegration_quotient (hρ : ρ ≠ 0) (hν : HomQadNu F ρ ν)
    (hθ : HomQadTheta F ρ θ) (hg : HomQadTamagawa F dg) (c : Fˣ)
    {σ : HomQacAdele F → HomQadGroup F} (hσ : ∀ y, homQadProj F (σ y) = y)
    {D : Set (HomQadTorus F)} (hDm : MeasurableSet D)
    (hD : IsFundamentalDomain (homQadRational F) D θ) {Ω : Set (HomQadGroup F)}
    (hΩ : IsFundamentalDomain (homQadGamma F) Ω dg) {f : HomQadGroup F → ℝ≥0∞} (hf : Measurable f)
    (hfi : ∀ γ ∈ homQadGamma F, ∀ g, f (γ * g) = f g) :
    ∫⁻ g in Ω, f g ∂dg = ∫⁻ y, ENNReal.ofReal (homQacHeight F c y) *
      ∫⁻ t in D, f (homQadTorus F t * σ y) ∂θ ∂ν := by
  haveI := hom_qad_theta_haar hρ hθ
  haveI := (hom_qad_tamagawa_haar hg).1
  obtain ⟨q, hq, h1, h2⟩ := hom_qad_coordinate hρ hν hθ hg
  have hi := (hom_qad_torus_embedding F).injective
  have hE := hD.preimage_of_equiv hq
    (e := (homQadRational F).equivMapOfInjective (homQadTorus F) hi) (MulEquiv.bijective _)
    fun γ g => h1 γ.1 g
  have hEm := hq.measurable hDm
  rw [hΩ.setLIntegral_eq hE f fun γ g => hfi γ.1 γ.2 g, ← lintegral_indicator hEm,
    hom_qad_disintegration_section hρ hν hθ hg c (hf.indicator hEm)]
  refine lintegral_congr fun y => congrArg _ ?_
  obtain ⟨s, hs, -⟩ := (hom_qad_fiber F (homQadSection F y) (σ y)).mp
    ((hσ y).trans (hom_qad_section F y).symm)
  let φ : HomQadTorus F → ℝ≥0∞ := fun t => f (homQadTorus F t * homQadSection F y)
  have h3 : ∫⁻ t, (q ⁻¹' D).indicator f (homQadTorus F t * homQadSection F y) ∂θ =
      ∫⁻ t in D, φ t ∂θ := by
    rw [← lintegral_indicator hDm]
    refine lintegral_congr fun t => ?_
    have h4 : q (homQadTorus F t * homQadSection F y) = t := by rw [h1, h2, mul_one]
    by_cases h : t ∈ D
    · rw [indicator_of_mem h, indicator_of_mem (by rwa [mem_preimage, h4])]
    · rw [indicator_of_not_mem h, indicator_of_not_mem (by rwa [mem_preimage, h4])]
  have h5 (γ : homQadRational F) (t : HomQadTorus F) : φ (γ • t) = φ t := by
    show f (homQadTorus F (γ.1 * t) * homQadSection F y) = _
    rw [map_mul, mul_assoc]
    exact hfi _ ⟨γ.1, γ.2, rfl⟩ _
  haveI : SMulCommClass (HomQadTorus F) (homQadRational F) (HomQadTorus F) :=
    ⟨fun a b x => mul_left_comm a b.1 x⟩
  have h6 := (measurePreserving_smul s θ).setLIntegral_comp_emb
    (measurableEmbedding_const_smul s) φ D
  have h7 := hD.setLIntegral_eq (hD.smul_of_comm s) φ h5
  refine h3.trans (h7.trans (h6.symm.trans (lintegral_congr fun t => ?_)))
  show f (homQadTorus F (s * t) * homQadSection F y) = f (homQadTorus F t * σ y)
  rw [← hs, ← mul_assoc, ← map_mul, mul_comm s t]

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
theorem hom_qad_principal (c : Fˣ) :
    homQadTorusMap F (homQadPrincipal F c) = homQtmPrincipal F c := by
  refine Subtype.ext (funext fun v => Units.ext ?_)
  exact congrFun (congrArg DFunLike.coe (hom_qso_ev_principal F v)) (c : F)

/-- **The mass τ(T) = 1.** Let ρ be the residue of ζ_F at 1. For every fundamental
domain D of T(F) in the ideles and every Borel set B ⊆ ℝ, the part of D with log |t| ∈ B has
the measure vol(B). So the fibers of log |·| on T(F)\T(𝔸_F) have the mass τ(T) = 1. -/
theorem hom_qad_fiber_mass (hρ : HomQhnResidue F ρ) (hθ : HomQadTheta F ρ θ)
    {D : Set (HomQadTorus F)} (hD : IsFundamentalDomain (homQadRational F) D θ) {B : Set ℝ}
    (hB : MeasurableSet B) : θ (homQadLog F ⁻¹' B ∩ D) = volume B := by
  haveI : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  haveI := hom_qad_theta_haar hρ.1 hθ
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨d, hd, hLd, hda⟩ := hom_qhn_scaling F
  have hθ' := (hom_qad_theta_iff F θ).mp hθ
  obtain ⟨⟨ν, hν, -⟩, -, ⟨dg, hg, -⟩⟩ := hom_qhn_specified F ρ
  haveI m2 := (hom_qhn_sigma hν hθ' hg).2.1
  haveI m3 := (hom_qhn_invariant hθ' hg).1
  haveI := hom_rhd_subgroup_mul (homQhnIdeles (HomOhcCompletion F))
  haveI := hom_rhd_subgroup_inv (homQhnIdeles (HomOhcCompletion F))
  let L := homQhnLog (HomOhcCompletion F)
  let N := homQtmNormDomain F w
  have hN : MeasurableSet N := hom_qtm_norm_domain_measurable F w
  let p : homQhnIdeles (HomOhcCompletion F) → L.ker :=
    fun h => ⟨h * (d (L h).toAdd)⁻¹, hom_rhd_kernel_mem L hLd h⟩
  have hp : Measurable p := hom_qhn_kernel_proj_measurable L hom_qhn_log_measurable hd hLd
  let e := homQadTorusEquiv F
  have hlog : Measurable (homQadLog F) := hom_qhn_log_measurable.comp e.measurable
  have hlc (c : Fˣ) : L (homQtmPrincipal F c) = 1 := hom_qtm_principal_log F c
  have hpc (c : Fˣ) (h) : p (homQtmPrincipal F c * h) =
      (⟨homQtmPrincipal F c, MonoidHom.mem_ker.mpr (hlc c)⟩ : L.ker) * p h := by
    refine Subtype.ext ?_
    show homQtmPrincipal F c * h * (d (L (homQtmPrincipal F c * h)).toAdd)⁻¹ =
      homQtmPrincipal F c * (h * (d (L h).toAdd)⁻¹)
    rw [map_mul, hlc, one_mul, mul_assoc]
  have hact (c : Fˣ) (t : HomQadTorus F) : homQadTorusMap F (homQadPrincipal F c * t) =
      homQtmPrincipal F c * homQadTorusMap F t := by
    rw [← hom_qad_principal]
    exact map_mul (homQadTorusMap F) _ _
  let D₀ : Set (HomQadTorus F) := (fun t => p (homQadTorusMap F t)) ⁻¹' N
  have hD₀m : MeasurableSet D₀ := (hp.comp e.measurable) hN
  have hD₀ : IsFundamentalDomain (homQadRational F) D₀ θ := by
    refine IsFundamentalDomain.mk' hD₀m.nullMeasurableSet fun t => ?_
    obtain ⟨⟨_, ⟨c, rfl⟩⟩, hc, hu⟩ := hom_qtm_norm_domain_unique F w (p (homQadTorusMap F t))
    refine ⟨⟨_, ⟨c, rfl⟩⟩, ?_, ?_⟩
    · show p (homQadTorusMap F (_ * t)) ∈ N
      rw [hact, hpc]
      exact hc
    · rintro ⟨_, ⟨c', rfl⟩⟩ hc'
      have h1 : p (homQadTorusMap F (homQadPrincipal F c' * t)) ∈ N := hc'
      rw [hact, hpc] at h1
      have h2 := congrArg (fun γ => γ.1.1) (hu ⟨_, ⟨c', rfl⟩⟩ h1)
      have h3 : c' = c := hom_qtm_principal_injective F h2
      rw [h3]
  have hinv (γ : homQadRational F) :
      (fun t => γ • t) ⁻¹' (homQadLog F ⁻¹' B) = homQadLog F ⁻¹' B := by
    obtain ⟨_, ⟨c, rfl⟩⟩ := γ
    ext t
    show (L (homQadTorusMap F (_ * t))).toAdd ∈ B ↔ (L (homQadTorusMap F t)).toAdd ∈ B
    rw [hact, map_mul, hlc, one_mul]
  rw [hD.measure_set_eq hD₀ (hlog hB) hinv]
  have hmass : homQhnKernel L hLd (θ.map e) N = 1 :=
    hom_qtm_mass_one F hρ hθ' hd hLd hda (hom_qtm_fundamental F w _)
  have hF : Measurable fun x : ℝ × L.ker => B.indicator (1 : ℝ → ℝ≥0∞) x.1 * N.indicator 1 x.2 :=
    ((measurable_one.indicator hB).comp measurable_fst).mul
      ((measurable_one.indicator hN).comp measurable_snd)
  have h1 := hom_qhn_kernel_lintegral L hom_qhn_log_measurable hd hLd hda (θ.map e) hF
  rw [lintegral_map_equiv] at h1
  have h2 (t : HomQadTorus F) : B.indicator (1 : ℝ → ℝ≥0∞) (L (e t)).toAdd *
      N.indicator (1 : L.ker → ℝ≥0∞) (p (e t)) =
        (homQadLog F ⁻¹' B ∩ D₀).indicator (1 : HomQadTorus F → ℝ≥0∞) t := by
    have h3 : (L (e t)).toAdd ∈ B ↔ t ∈ homQadLog F ⁻¹' B := Iff.rfl
    have h4 : p (e t) ∈ N ↔ t ∈ D₀ := Iff.rfl
    by_cases h5 : t ∈ homQadLog F ⁻¹' B <;> by_cases h6 : t ∈ D₀ <;>
      simp [indicator, h3, h4, h5, h6, -mem_preimage]
  have h3 : θ (homQadLog F ⁻¹' B ∩ D₀) = ∫⁻ t, B.indicator (1 : ℝ → ℝ≥0∞) (L (e t)).toAdd *
      N.indicator (1 : L.ker → ℝ≥0∞) (p (e t)) ∂θ := by
    simp only [h2]
    exact (lintegral_indicator_one ((hlog hB).inter hD₀m)).symm
  refine h3.trans (h1.symm.trans ?_)
  have h4 (k : L.ker) : ∫⁻ s : ℝ, B.indicator (1 : ℝ → ℝ≥0∞) s * N.indicator 1 k =
      volume B * N.indicator 1 k := by
    rw [lintegral_mul_const _ (measurable_one.indicator hB), lintegral_indicator_one hB]
  simp only [h4]
  rw [lintegral_const_mul _ (measurable_one.indicator hN), lintegral_indicator_one hN, hmass,
    mul_one]

/-- There is a measurable set with exactly one point in every orbit of T(F) on the ideles. -/
theorem hom_qad_domain : ∃ D : Set (HomQadTorus F), MeasurableSet D ∧
    ∀ t, ∃! γ : homQadRational F, γ • t ∈ D := by
  haveI : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  refine ⟨homQadTorusEquiv F ⁻¹' homQtmDomain F w,
    (homQadTorusEquiv F).measurable (hom_qtm_domain_measurable F w), fun t => ?_⟩
  have hact (c : Fˣ) : homQadTorusMap F (homQadPrincipal F c * t) =
      homQtmPrincipal F c * homQadTorusMap F t := by
    rw [← hom_qad_principal]
    exact map_mul (homQadTorusMap F) _ _
  obtain ⟨c, hc, hu⟩ := hom_qtm_domain_unique F w (homQadTorusMap F t)
  refine ⟨⟨_, ⟨c, rfl⟩⟩, ?_, ?_⟩
  · show homQadTorusMap F (_ * t) ∈ homQtmDomain F w
    rw [hact]
    exact hc
  · rintro ⟨_, ⟨c', rfl⟩⟩ hc'
    have h1 : homQadTorusMap F (homQadPrincipal F c' * t) ∈ homQtmDomain F w := hc'
    rw [hact] at h1
    rw [hu c' h1]

variable (F)

/-- **(13.5) for U = (ℙ¹ × ℙ¹) \ Δ over every number field F, with no hypothesis.** The residue ρ of
ζ_F exists, and so do the specified measures ν on U(𝔸_F), θ on 𝔸_Fˣ and dg on SL₂(𝔸_F). The
measures dg and θ are Haar measures. The identity holds on SL₂(𝔸_F), and on T(F)\SL₂(𝔸_F) with
fibers of mass τ(T) = 1. -/
theorem hom_qad_number_field (c : Fˣ) :
    ∃ (ρ : ℝ≥0) (ν : Measure (HomQacAdele F)) (θ : Measure (HomQadTorus F))
      (dg : Measure (HomQadGroup F)), HomQhnResidue F ρ ∧ HomQadNu F ρ ν ∧ HomQadTheta F ρ θ ∧
      HomQadTamagawa F dg ∧ dg.IsHaarMeasure ∧ dg.IsMulRightInvariant ∧ θ.IsHaarMeasure ∧
      (∀ σ : HomQacAdele F → HomQadGroup F, (∀ y, homQadProj F (σ y) = y) →
        ∀ f : HomQadGroup F → ℝ≥0∞, Measurable f →
          ∫⁻ g, f g ∂dg = ∫⁻ y, ENNReal.ofReal (homQacHeight F c y) *
            ∫⁻ t, f (homQadTorus F t * σ y) ∂θ ∂ν) ∧
      ∃ (D : Set (HomQadTorus F)) (Ω : Set (HomQadGroup F)),
        IsFundamentalDomain (homQadRational F) D θ ∧ IsFundamentalDomain (homQadGamma F) Ω dg ∧
        (∀ B : Set ℝ, MeasurableSet B → θ (homQadLog F ⁻¹' B ∩ D) = volume B) ∧
        ∀ σ : HomQacAdele F → HomQadGroup F, (∀ y, homQadProj F (σ y) = y) →
          ∀ f : HomQadGroup F → ℝ≥0∞, Measurable f → (∀ γ ∈ homQadGamma F, ∀ g, f (γ * g) = f g) →
            ∫⁻ g in Ω, f g ∂dg = ∫⁻ y, ENNReal.ofReal (homQacHeight F c y) *
              ∫⁻ t in D, f (homQadTorus F t * σ y) ∂θ ∂ν := by
  have hρ := hom_qtm_residue F
  obtain ⟨⟨ν, hν, -⟩, ⟨θ, hθ, -⟩, ⟨dg, hg, -⟩⟩ := hom_qad_specified F (homQtmResidue F).toNNReal
  obtain ⟨D, hDm, hDu⟩ := hom_qad_domain (F := F)
  have hD : IsFundamentalDomain (homQadRational F) D θ := .mk' hDm.nullMeasurableSet hDu
  obtain ⟨q, hq, h1, -⟩ := hom_qad_coordinate hρ.1 hν hθ hg
  have hΩ := hD.preimage_of_equiv hq
    (e := (homQadRational F).equivMapOfInjective (homQadTorus F)
      (hom_qad_torus_embedding F).injective) (MulEquiv.bijective _) fun γ g => h1 γ.1 g
  exact ⟨_, ν, θ, dg, hρ, hν, hθ, hg, (hom_qad_tamagawa_haar hg).1, (hom_qad_tamagawa_haar hg).2,
    hom_qad_theta_haar hρ.1 hθ,
    fun σ hσ f hf => hom_qad_disintegration hρ.1 hν hθ hg c hσ hf, D, _, hD, hΩ,
    fun B hB => hom_qad_fiber_mass hρ hθ hD hB,
    fun σ hσ f hf hfi => hom_qad_disintegration_quotient hρ.1 hν hθ hg c hσ hDm hD hΩ hf hfi⟩

end Main

end

end Manin
