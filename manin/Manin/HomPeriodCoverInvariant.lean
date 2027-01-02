import Manin.HomPeriodCoverAveraging
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Dynamics.Ergodic.RadonNikodym
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! The averaging step at the end of Theorem 14.4.  Let `π : Bt → B` be a homomorphism with normal
image that maps `Γt` into `Γ`.  The normalized measure on `Γt\Bt` has an image on `Γ\B` for each
translate by `b`.  The average of these images over `Γ\B` is the normalized invariant measure.  If
`Γ π(Bt)` has finite index, the average is a finite sum with equal weights, and this is the field
`full_eq` of `HomCoverMeasures`.  The kernel, the index and the rational points that do not lift are
arbitrary.  The application to adelic groups and the limits for the covers are not treated. -/

namespace Manin

open Filter Function MeasureTheory Measure Set Topology
open scoped ENNReal NNReal ProbabilityTheory

/-! ## Invariant measures and their uniqueness -/

/-- The group carries a nonzero σ-finite left-invariant measure. -/
def HomPciHaar (S : Type*) [Group S] [MeasurableSpace S] : Prop :=
  ∃ ν : Measure S, SigmaFinite ν ∧ ν.IsMulLeftInvariant ∧ ν ≠ 0

/-- A measure on a right `S`-space is invariant under every right translation. -/
def HomPciInvariant {Q S : Type*} [MeasurableSpace Q] (act : Q → S → Q) (μ : Measure Q) : Prop :=
  ∀ b, μ.map (fun x => act x b) = μ

/-- `HomPciHaar` holds for locally compact second countable groups. -/
theorem hom_pci_haar (S : Type*) [Group S] [TopologicalSpace S] [IsTopologicalGroup S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] :
    HomPciHaar S :=
  ⟨haar, inferInstance, inferInstance, NeZero.ne _⟩

section Unique

variable {S Q : Type*} [Group S] [MeasurableSpace S] [MeasurableMul S] [MeasurableSpace Q]
  {act : Q → S → Q}

/-- An invariant measure carried by one orbit gives mass zero to a set which one orbit point
meets in a null set of translations. -/
theorem hom_pci_null (hact : Measurable (uncurry act))
    (hmul : ∀ x a b, act (act x a) b = act x (a * b)) {ν : Measure S} [SigmaFinite ν]
    [ν.IsMulLeftInvariant] (hν : ν ≠ 0) {μ : Measure Q} [IsFiniteMeasure μ]
    (hμ : HomPciInvariant act μ) (x₀ : Q)
    (ho : ∀ A, MeasurableSet A → (∀ a, act x₀ a ∉ A) → μ A = 0) {E : Set Q}
    (hE : MeasurableSet E) {a : S} (ha : ν {b | act (act x₀ a) b ∈ E} = 0) : μ E = 0 := by
  have hP : MeasurableSet {p : Q × S | act p.1 p.2 ∈ E} := hact hE
  have hpt : ∀ a', ν {b | act (act x₀ a') b ∈ E} = 0 := by
    intro a'
    have hs : {b | act (act x₀ a') b ∈ E} =
        (fun b => (a⁻¹ * a') * b) ⁻¹' {b | act (act x₀ a) b ∈ E} := by
      ext b
      simp only [mem_setOf_eq, mem_preimage, hmul]
      rw [← mul_assoc, mul_inv_cancel_left]
    rw [hs, measure_preimage_mul, ha]
  have hz : (μ.prod ν) {p : Q × S | act p.1 p.2 ∈ E} = 0 := by
    rw [measure_prod_null hP]
    have hm : Measurable fun y => ν (Prod.mk y ⁻¹' {p : Q × S | act p.1 p.2 ∈ E}) :=
      measurable_measure_prodMk_left hP
    exact ho _ (hm (measurableSet_singleton 0)).compl fun a' h => h (hpt a')
  rw [prod_apply_symm hP] at hz
  have hc : ∀ b, μ ((fun x => (x, b)) ⁻¹' {p : Q × S | act p.1 p.2 ∈ E}) = μ E := by
    intro b
    have hb := congrArg (fun m : Measure Q => m E) (hμ b)
    dsimp only at hb
    have hmb : Measurable fun x => act x b := hact.comp (measurable_id.prodMk measurable_const)
    rwa [map_apply hmb hE] at hb
  simp only [hc, lintegral_const, mul_eq_zero, measure_univ_eq_zero, hν, or_false] at hz
  exact hz

/-- Uniqueness of a finite invariant measure of given mass carried by one orbit. -/
theorem hom_pci_unique (hS : HomPciHaar S) (hact : Measurable (uncurry act))
    (hmul : ∀ x a b, act (act x a) b = act x (a * b)) {μ₁ μ₂ : Measure Q}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₁ : HomPciInvariant act μ₁) (h₂ : HomPciInvariant act μ₂) (x₀ : Q)
    (o₁ : ∀ A, MeasurableSet A → (∀ a, act x₀ a ∉ A) → μ₁ A = 0)
    (o₂ : ∀ A, MeasurableSet A → (∀ a, act x₀ a ∉ A) → μ₂ A = 0)
    (hm : μ₁ univ = μ₂ univ) : μ₁ = μ₂ := by
  obtain ⟨ν, _, _, hν⟩ := hS
  have hactb : ∀ b, Measurable fun x => act x b := fun b =>
    hact.comp (measurable_id.prodMk measurable_const)
  by_cases h0 : μ₁ = 0
  · rw [h0] at hm ⊢
    exact (measure_univ_eq_zero.mp (by simpa using hm.symm)).symm
  set m := μ₁ + μ₂ with hmdef
  have hminv : HomPciInvariant act m := fun b => by
    rw [hmdef, Measure.map_add _ _ (hactb b), h₁ b, h₂ b]
  have om : ∀ A, MeasurableSet A → (∀ a, act x₀ a ∉ A) → m A = 0 := fun A hA h => by
    rw [hmdef, Measure.add_apply, o₁ A hA h, o₂ A hA h, add_zero]
  set h := μ₁.rnDeriv m
  have hh : Measurable h := measurable_rnDeriv _ _
  have hN : MeasurableSet {p : Q × S | h (act p.1 p.2) ≠ h p.1} :=
    (measurableSet_eq_fun' (hh.comp hact) (hh.comp measurable_fst)).compl
  have hz : (m.prod ν) {p : Q × S | h (act p.1 p.2) ≠ h p.1} = 0 := by
    rw [prod_apply_symm hN]
    rw [lintegral_eq_zero_iff (measurable_measure_prodMk_right hN)]
    refine Eventually.of_forall fun b => ?_
    exact MeasurePreserving.rnDeriv_comp_aeEq ⟨hactb b, h₁ b⟩ ⟨hactb b, hminv b⟩
  rw [measure_prod_null hN] at hz
  obtain ⟨a, ha⟩ : ∃ a, ν {b | h (act (act x₀ a) b) ≠ h (act x₀ a)} = 0 := by
    by_contra hcon
    have hcon' : ∀ a, ¬ ν {b | h (act (act x₀ a) b) ≠ h (act x₀ a)} = 0 := fun a ha => hcon ⟨a, ha⟩
    have hP : MeasurableSet {y | ν (Prod.mk y ⁻¹' {p : Q × S | h (act p.1 p.2) ≠ h p.1}) = 0} :=
      measurable_measure_prodMk_left hN (measurableSet_singleton 0)
    have hu : m univ = 0 := by
      rw [← measure_add_measure_compl hP, om _ hP hcon']
      simpa using hz
    exact h0 (measure_univ_eq_zero.mp (by
      rw [hmdef, Measure.add_apply, add_eq_zero] at hu
      exact hu.1))
  have hE : MeasurableSet {z | h z ≠ h (act x₀ a)} := (hh (measurableSet_singleton _)).compl
  have hnull := hom_pci_null hact hmul hν hminv x₀ om hE ha
  have hac : μ₁ ≪ m := by
    rw [hmdef]; exact Measure.le_add_right le_rfl |>.absolutelyContinuous
  have hconst : μ₁ = h (act x₀ a) • m := by
    rw [← withDensity_const, ← withDensity_rnDeriv_eq _ _ hac]
    exact (withDensity_congr_ae (show h =ᵐ[m] fun _ => h (act x₀ a) from hnull)).symm ▸ rfl
  generalize h (act x₀ a) = c at hconst
  have hfin : μ₁ univ ≠ ∞ := measure_ne_top _ _
  have hpos : μ₁ univ ≠ 0 := fun h => h0 (measure_univ_eq_zero.mp h)
  have hc : c * 2 = 1 := by
    have hu := congrArg (fun m : Measure Q => m univ) hconst
    simp only [hmdef, Measure.smul_apply, Measure.add_apply, ← hm, smul_eq_mul, ← two_mul] at hu
    rw [← mul_assoc] at hu
    exact ((ENNReal.mul_eq_right hpos hfin).mp hu.symm)
  ext A _
  have hA := congrArg (fun m : Measure Q => 2 * m A) hconst
  simp only [hmdef, Measure.smul_apply, Measure.add_apply, smul_eq_mul, ← mul_assoc,
    mul_comm (2 : ℝ≥0∞) c, hc, one_mul, two_mul] at hA
  exact (ENNReal.add_right_inj (measure_ne_top _ _)).mp hA

end Unique
/-! ## Quotient charts -/

/-- A measurable model `Q` of `Γ\B` with its right action of `B`.  The points of `Q` are the
cosets `Γ b`: `rel` says that two points of `B` have the same image exactly when they differ by `Γ`
on the left. The last field says that `Q` has the quotient σ-algebra. -/
structure HomPciChart (B Q : Type*) [Group B] [MeasurableSpace B] [MeasurableSpace Q]
    (Γ : Subgroup B) where
  q : B → Q
  act : Q → B → Q
  surj : Surjective q
  rel : ∀ a b, q a = q b ↔ b * a⁻¹ ∈ Γ
  act_q : ∀ a b, act (q a) b = q (a * b)
  measurable_q : Measurable q
  measurable_act : Measurable (uncurry act)
  descend : ∀ E, MeasurableSet (q ⁻¹' E) → MeasurableSet E

section Chart

variable {B Q : Type*} [Group B] [MeasurableSpace B] [MeasurableSpace Q] {Γ : Subgroup B}

theorem hom_pci_act_mul (X : HomPciChart B Q Γ) (x : Q) (a b : B) :
    X.act (X.act x a) b = X.act x (a * b) := by
  obtain ⟨c, rfl⟩ := X.surj x
  simp only [X.act_q, mul_assoc]

theorem hom_pci_act_measurable (X : HomPciChart B Q Γ) (b : B) :
    Measurable fun x => X.act x b :=
  X.measurable_act.comp (measurable_id.prodMk measurable_const)

theorem hom_pci_q_left (X : HomPciChart B Q Γ) {γ : B} (hγ : γ ∈ Γ) (b : B) :
    X.q (γ * b) = X.q b :=
  ((X.rel _ _).mpr (by rwa [mul_inv_cancel_right])).symm

theorem hom_pci_descend (X : HomPciChart B Q Γ) {Z : Type*} [MeasurableSpace Z] {f : Q → Z}
    (hf : Measurable (f ∘ X.q)) : Measurable f :=
  fun _ hE => X.descend _ (hf hE)

/-- The invariant measure on `Γ\B` is unique for its mass.  This is the Haar uniqueness used in
the manuscript.  It is proved here, and discreteness of `Γ` is not needed. -/
theorem hom_pci_chart_unique [MeasurableMul B] (X : HomPciChart B Q Γ) (hB : HomPciHaar B)
    {μ₁ μ₂ : Measure Q} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h₁ : HomPciInvariant X.act μ₁) (h₂ : HomPciInvariant X.act μ₂)
    (hm : μ₁ univ = μ₂ univ) : μ₁ = μ₂ := by
  have ho : ∀ A : Set Q, (∀ a, X.act (X.q 1) a ∉ A) → A = ∅ := fun A h => by
    refine eq_empty_of_forall_not_mem fun x hx => ?_
    obtain ⟨a, rfl⟩ := X.surj x
    exact h a (by rwa [X.act_q, one_mul])
  exact hom_pci_unique hB X.measurable_act (hom_pci_act_mul X) h₁ h₂ (X.q 1)
    (fun A _ h => by rw [ho A h, measure_empty]) (fun A _ h => by rw [ho A h, measure_empty]) hm

/-- The image on `Γ\B` of a right-invariant measure on `B` is invariant.  For compact `B` this
gives the normalized measure. -/
theorem hom_pci_map_invariant [MeasurableMul B] (X : HomPciChart B Q Γ) (ν : Measure B)
    [ν.IsMulRightInvariant] : HomPciInvariant X.act (ν.map X.q) := by
  intro b
  rw [map_map (hom_pci_act_measurable X b) X.measurable_q]
  have h : (fun x => X.act x b) ∘ X.q = X.q ∘ fun a => a * b := funext fun a => X.act_q a b
  rw [h, ← map_map X.measurable_q (measurable_mul_const b), map_mul_right_eq_self]

end Chart

/-- The actual quotient `Γ\B` by a closed subgroup of a Polish group is a chart. -/
def homPciQuotient {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [PolishSpace B] [MeasurableSpace B] [BorelSpace B] (Γ : Subgroup B)
    (hΓ : IsClosed (Γ : Set B)) :
    HomPciChart B (Quotient (QuotientGroup.rightRel Γ)) Γ where
  q := Quotient.mk _
  act x b := Quotient.map' (s₁ := QuotientGroup.rightRel Γ) (s₂ := QuotientGroup.rightRel Γ)
    (fun a => a * b) (fun a a' h => by
      rw [QuotientGroup.rightRel_apply] at h ⊢
      simpa [mul_assoc] using h) x
  surj := Quotient.mk_surjective
  rel a b := by rw [Quotient.eq, QuotientGroup.rightRel_apply]
  act_q _ _ := rfl
  measurable_q := measurable_quotient_mk''
  descend _ h := h
  measurable_act := by
    have hopen : IsOpenMap (Quotient.mk (QuotientGroup.rightRel Γ)) :=
      isOpenMap_quotient_mk'_mul (Γ := Γ) (T := B)
    have hq : IsOpenQuotientMap (Quotient.mk (QuotientGroup.rightRel Γ)) :=
      ⟨Quotient.mk_surjective, continuous_quotient_mk', hopen⟩
    haveI : SecondCountableTopology (Quotient (QuotientGroup.rightRel Γ)) :=
      TopologicalSpace.Quotient.secondCountableTopology hopen
    haveI : T1Space (Quotient (QuotientGroup.rightRel Γ)) := ⟨fun x => by
      obtain ⟨a, rfl⟩ := Quotient.mk_surjective x
      rw [← hq.isQuotientMap.isClosed_preimage]
      have hs : Quotient.mk (QuotientGroup.rightRel Γ) ⁻¹' {Quotient.mk _ a} =
          (fun b => a * b⁻¹) ⁻¹' (Γ : Set B) := by
        ext b
        rw [mem_preimage, mem_singleton_iff, Quotient.eq, QuotientGroup.rightRel_apply]
        rfl
      rw [hs]
      exact hΓ.preimage (continuous_const.mul continuous_inv)⟩
    haveI : BorelSpace (Quotient (QuotientGroup.rightRel Γ)) := Quotient.borelSpace
    refine Continuous.measurable ?_
    rw [(hq.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff]
    exact continuous_quotient_mk'.comp (continuous_fst.mul continuous_snd)

/-! ## The cover and its component measures -/

/-- The cover data: a measurable homomorphism `π : Bt → B` that maps the rational subgroup `Γt`
into `Γ` and whose image is normal.  The kernel may be nontrivial, the image may be smaller than
`B`, and rational points of the image need not lift. -/
structure HomPciCover {Bt B : Type*} [Group Bt] [Group B] [MeasurableSpace Bt] [MeasurableSpace B]
    (Γt : Subgroup Bt) (Γ : Subgroup B) where
  π : Bt →* B
  measurable_π : Measurable π
  rational : ∀ γ ∈ Γt, π γ ∈ Γ
  normal : π.range.Normal

section Cover

variable {Bt B Qt Q : Type*} [Group Bt] [Group B] [MeasurableSpace Bt] [MeasurableSpace B]
  [MeasurableSpace Qt] [MeasurableSpace Q] {Γt : Subgroup Bt} {Γ : Subgroup B}

/-- The map `Γt\Bt → Γ\B` induced by the cover, followed by translation by `b`. -/
noncomputable def homPciMap (P : HomPciCover Γt Γ) (Xt : HomPciChart Bt Qt Γt)
    (X : HomPciChart B Q Γ) (b : B) (x : Qt) : Q :=
  X.act (X.q (P.π (surjInv Xt.surj x))) b

variable (P : HomPciCover Γt Γ) (Xt : HomPciChart Bt Qt Γt) (X : HomPciChart B Q Γ)

theorem hom_pci_map_q (b : B) (h : Bt) : homPciMap P Xt X b (Xt.q h) = X.q (P.π h * b) := by
  rw [homPciMap, X.act_q, X.rel]
  have hr := (Xt.rel _ _).mp (surjInv_eq Xt.surj (Xt.q h))
  have hg := P.rational _ hr
  simp only [map_mul, map_inv] at hg
  simpa [mul_assoc] using hg

theorem hom_pci_map_measurable_pair :
    Measurable fun p : Qt × B => homPciMap P Xt X p.2 p.1 := by
  have h1 : Measurable fun x => homPciMap P Xt X 1 x := by
    refine hom_pci_descend Xt ?_
    have : (fun x => homPciMap P Xt X 1 x) ∘ Xt.q = X.q ∘ P.π := by
      funext h; simp [hom_pci_map_q]
    rw [this]
    exact X.measurable_q.comp P.measurable_π
  have h2 : (fun p : Qt × B => homPciMap P Xt X p.2 p.1) =
      uncurry X.act ∘ fun p : Qt × B => (homPciMap P Xt X 1 p.1, p.2) := by
    funext p
    simp [homPciMap, hom_pci_act_mul]
  rw [h2]
  exact X.measurable_act.comp ((h1.comp measurable_fst).prodMk measurable_snd)

theorem hom_pci_map_measurable (b : B) : Measurable (homPciMap P Xt X b) :=
  (hom_pci_map_measurable_pair P Xt X).comp (measurable_id.prodMk measurable_const)

/-- The component measure: the image of `μt` under `h ↦ [π(h) b]`. -/
noncomputable def homPciComponent (μt : Measure Qt) (b : B) : Measure Q :=
  μt.map (homPciMap P Xt X b)

variable (μt : Measure Qt)

theorem hom_pci_component_univ (b : B) : homPciComponent P Xt X μt b univ = μt univ := by
  rw [homPciComponent, map_apply (hom_pci_map_measurable P Xt X b) MeasurableSet.univ,
    preimage_univ]

/-- Right translation moves the component measure at `b` to the one at `b * a`. -/
theorem hom_pci_component_translate (a b : B) :
    (homPciComponent P Xt X μt b).map (fun x => X.act x a) =
      homPciComponent P Xt X μt (b * a) := by
  rw [homPciComponent, map_map (hom_pci_act_measurable X a) (hom_pci_map_measurable P Xt X b)]
  congr 1
  funext x
  simp [homPciMap, hom_pci_act_mul]

/-- Right invariance on the cover absorbs the image of the cover. -/
theorem hom_pci_component_range (hμt : HomPciInvariant Xt.act μt) (k : Bt) (b : B) :
    homPciComponent P Xt X μt (P.π k * b) = homPciComponent P Xt X μt b := by
  conv_rhs => rw [homPciComponent, ← hμt k,
    map_map (hom_pci_map_measurable P Xt X b) (hom_pci_act_measurable Xt k)]
  rw [homPciComponent]
  congr 1
  funext x
  obtain ⟨h, rfl⟩ := Xt.surj x
  rw [comp_apply, Xt.act_q, hom_pci_map_q, hom_pci_map_q, map_mul, mul_assoc]

/-- The component measure depends only on the class of `b` in `Γ\B`.  The manuscript uses rational
conjugation and its lift to the cover here.  Normality of the image suffices: both measures are
invariant under the conjugate action of the cover and are carried by the same orbit. -/
theorem hom_pci_component_rational [MeasurableMul Bt] [MeasurableMul B] (hBt : HomPciHaar Bt)
    [IsFiniteMeasure μt] (hμt : HomPciInvariant Xt.act μt) {γ : B} (hγ : γ ∈ Γ) (b : B) :
    homPciComponent P Xt X μt (γ * b) = homPciComponent P Xt X μt b := by
  haveI : ∀ c, IsFiniteMeasure (homPciComponent P Xt X μt c) := fun c =>
    ⟨by rw [hom_pci_component_univ]; exact measure_lt_top _ _⟩
  let act : Q → Bt → Q := fun x k => X.act x (b⁻¹ * P.π k * b)
  have hact : Measurable (uncurry act) := X.measurable_act.comp
    (measurable_fst.prodMk (((P.measurable_π.comp measurable_snd).const_mul _).mul_const _))
  have hmul : ∀ x k l, act (act x k) l = act x (k * l) := fun x k l => by
    simp only [act, hom_pci_act_mul, map_mul]
    congr 1
    group
  have hconj : ∀ k, ∃ l, γ * P.π k * γ⁻¹ = P.π l := fun k => by
    obtain ⟨l, hl⟩ := P.normal.conj_mem (P.π k) ⟨k, rfl⟩ γ
    exact ⟨l, hl.symm⟩
  have hconj' : ∀ k, ∃ l, γ⁻¹ * P.π k * γ = P.π l := fun k => by
    obtain ⟨l, hl⟩ := P.normal.conj_mem (P.π k) ⟨k, rfl⟩ γ⁻¹
    exact ⟨l, by rw [hl, inv_inv]⟩
  refine hom_pci_unique hBt hact hmul ?_ ?_ (X.q b) ?_ ?_ ?_
  · intro k
    obtain ⟨l, hl⟩ := hconj k
    have he : γ * b * (b⁻¹ * P.π k * b) = P.π l * (γ * b) := by rw [← hl]; group
    rw [hom_pci_component_translate, he, hom_pci_component_range P Xt X μt hμt]
  · intro k
    have he : b * (b⁻¹ * P.π k * b) = P.π k * b := by group
    rw [hom_pci_component_translate, he, hom_pci_component_range P Xt X μt hμt]
  · intro A hA h
    rw [homPciComponent, map_apply (hom_pci_map_measurable P Xt X _) hA]
    convert measure_empty (μ := μt)
    refine eq_empty_of_forall_not_mem fun x hx => ?_
    obtain ⟨k, rfl⟩ := Xt.surj x
    obtain ⟨l, hl⟩ := hconj' k
    apply h l
    rw [mem_preimage, hom_pci_map_q] at hx
    have he : P.π k * (γ * b) = γ * (b * (b⁻¹ * P.π l * b)) := by rw [← hl]; group
    rw [he, hom_pci_q_left X hγ] at hx
    simpa only [act, X.act_q] using hx
  · intro A hA h
    rw [homPciComponent, map_apply (hom_pci_map_measurable P Xt X _) hA]
    convert measure_empty (μ := μt)
    refine eq_empty_of_forall_not_mem fun x hx => ?_
    obtain ⟨k, rfl⟩ := Xt.surj x
    apply h k
    rw [mem_preimage, hom_pci_map_q] at hx
    have he : P.π k * b = b * (b⁻¹ * P.π k * b) := by group
    rw [he] at hx
    simpa only [act, X.act_q] using hx
  · rw [hom_pci_component_univ, hom_pci_component_univ]

end Cover

/-! ## The averaging identity -/

/-- The standing premises on the measures: both groups have a left Haar measure, and `μt`, `μ` are
the normalized right-invariant measures on `Γt\Bt` and `Γ\B`.  Nothing relates `μt` to `μ`. -/
structure HomPciNormalized {Bt B Qt Q : Type*} [Group Bt] [Group B] [MeasurableSpace Bt]
    [MeasurableSpace B] [MeasurableSpace Qt] [MeasurableSpace Q] {Γt : Subgroup Bt}
    {Γ : Subgroup B} (Xt : HomPciChart Bt Qt Γt) (X : HomPciChart B Q Γ) (μt : Measure Qt)
    (μ : Measure Q) : Prop where
  haar_cover : HomPciHaar Bt
  haar_full : HomPciHaar B
  prob_cover : IsProbabilityMeasure μt
  prob_full : IsProbabilityMeasure μ
  inv_cover : HomPciInvariant Xt.act μt
  inv_full : HomPciInvariant X.act μ

/-- `r` is a system of representatives for the cosets `N\B`. -/
def HomPciReps {B C : Type*} [Group B] (N : Subgroup B) (r : C → B) : Prop :=
  ∀ b, ∃! c, b * (r c)⁻¹ ∈ N

section Average

variable {Bt B Qt Q : Type*} [Group Bt] [Group B] [MeasurableSpace Bt] [MeasurableSpace B]
  [MeasurableSpace Qt] [MeasurableSpace Q] {Γt : Subgroup Bt} {Γ : Subgroup B}
  (P : HomPciCover Γt Γ) (Xt : HomPciChart Bt Qt Γt) (X : HomPciChart B Q Γ)
  (μt : Measure Qt) (μ : Measure Q)

/-- The component measure as a function on `Γ\B`. -/
noncomputable def homPciFamily (x : Q) : Measure Q :=
  homPciComponent P Xt X μt (surjInv X.surj x)

section
variable [MeasurableMul Bt] [MeasurableMul B] (hBt : HomPciHaar Bt) [IsFiniteMeasure μt]
  (hμt : HomPciInvariant Xt.act μt)
include hBt hμt

theorem hom_pci_family_q (b : B) :
    homPciFamily P Xt X μt (X.q b) = homPciComponent P Xt X μt b := by
  have h := (X.rel _ _).mp (surjInv_eq X.surj (X.q b)).symm
  have he : surjInv X.surj (X.q b) = (surjInv X.surj (X.q b) * b⁻¹) * b := by group
  rw [homPciFamily, he, hom_pci_component_rational P Xt X μt hBt hμt h]

theorem hom_pci_family_measurable : Measurable (homPciFamily P Xt X μt) := by
  refine measurable_of_measurable_coe _ fun E hE => hom_pci_descend X ?_
  have h : (fun x => homPciFamily P Xt X μt x E) ∘ X.q =
      fun b => μt ((fun x => (x, b)) ⁻¹' {p : Qt × B | homPciMap P Xt X p.2 p.1 ∈ E}) := by
    funext b
    rw [comp_apply, hom_pci_family_q P Xt X μt hBt hμt, homPciComponent,
      map_apply (hom_pci_map_measurable P Xt X b) hE]
    rfl
  rw [h]
  exact measurable_measure_prodMk_right (hom_pci_map_measurable_pair P Xt X hE)

/-- The average over `Γ\B`, for arbitrary finite invariant measures.  The mass of the cover
measure appears as a factor, so an unnormalized cover measure gives a multiple of `μ`. -/
theorem hom_pci_bind (hB : HomPciHaar B) [IsFiniteMeasure μ] (hμ : HomPciInvariant X.act μ) :
    μ.bind (homPciFamily P Xt X μt) = μt univ • μ := by
  have hk := hom_pci_family_measurable P Xt X μt hBt hμt
  have hmass : μ.bind (homPciFamily P Xt X μt) univ = (μt univ • μ) univ := by
    rw [bind_apply MeasurableSet.univ hk.aemeasurable]
    simp only [homPciFamily, hom_pci_component_univ, lintegral_const, Measure.smul_apply,
      smul_eq_mul]
  haveI : IsFiniteMeasure (μt univ • μ) := Measure.smul_finite μ (measure_ne_top _ _)
  haveI : IsFiniteMeasure (μ.bind (homPciFamily P Xt X μt)) :=
    ⟨by rw [hmass]; exact measure_lt_top _ _⟩
  refine hom_pci_chart_unique X hB (fun a => ?_) (fun a => ?_) hmass
  · have ha := hom_pci_act_measurable X a
    ext E hE
    rw [map_apply ha hE, bind_apply (ha hE) hk.aemeasurable, bind_apply hE hk.aemeasurable]
    have hl := lintegral_map (μ := μ) ((measurable_coe hE).comp hk) ha
    rw [hμ a] at hl
    refine Eq.trans ?_ hl.symm
    refine lintegral_congr fun x => ?_
    obtain ⟨b, rfl⟩ := X.surj x
    rw [comp_apply, X.act_q, hom_pci_family_q P Xt X μt hBt hμt,
      hom_pci_family_q P Xt X μt hBt hμt,
      ← hom_pci_component_translate, map_apply ha hE]
  · rw [Measure.map_smul, hμ a]

/-- The component measure is constant on the cosets of `Γ π(Bt)`. -/
theorem hom_pci_component_coset {n : B} (hn : n ∈ Γ ⊔ P.π.range) (b : B) :
    homPciComponent P Xt X μt (n * b) = homPciComponent P Xt X μt b := by
  let N : Subgroup B :=
    { carrier := {n | ∀ b, homPciComponent P Xt X μt (n * b) = homPciComponent P Xt X μt b}
      one_mem' := fun b => by rw [one_mul]
      mul_mem' := fun {m n} hm hn b => by rw [mul_assoc, hm, hn]
      inv_mem' := fun {n} hn b => by rw [← hn (n⁻¹ * b), mul_inv_cancel_left] }
  have hN : Γ ⊔ P.π.range ≤ N := sup_le
    (fun γ hγ b => hom_pci_component_rational P Xt X μt hBt hμt hγ b)
    (by rintro _ ⟨k, rfl⟩ b; exact hom_pci_component_range P Xt X μt hμt k b)
  exact hN hn b

/-- The finite sum over the cosets of `Γ π(Bt)` is invariant.  No measure on `Γ\B` is given. -/
theorem hom_pci_sum_invariant {C : Type*} [Fintype C] {r : C → B}
    (hr : HomPciReps (Γ ⊔ P.π.range) r) :
    HomPciInvariant X.act (∑ c, homPciComponent P Xt X μt (r c)) := by
  intro a
  choose σ hσ _ using fun c => hr (r c * a)
  have hinj : Injective σ := fun c d h => by
    have h1 := hσ c
    have h2 := hσ d
    rw [h] at h1
    have h3 := mul_mem h1 (inv_mem h2)
    have h4 : r c * (r d)⁻¹ ∈ Γ ⊔ P.π.range := by convert h3 using 1; group
    exact (hr (r c)).unique (by simp only [mul_inv_cancel, one_mem]) h4
  have hbij : Bijective σ := Finite.injective_iff_bijective.mp hinj
  have hmap : (∑ c, homPciComponent P Xt X μt (r c)).map (fun x => X.act x a) =
      ∑ c, (homPciComponent P Xt X μt (r c)).map (fun x => X.act x a) := by
    ext E hE
    simp only [map_apply (hom_pci_act_measurable X a) hE, Measure.finset_sum_apply]
  rw [hmap, ← hbij.sum_comp (fun c => homPciComponent P Xt X μt (r c))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hom_pci_component_translate]
  have he : r c * a = (r c * a * (r (σ c))⁻¹) * r (σ c) := by group
  rw [he, hom_pci_component_coset P Xt X μt hBt hμt (hσ c)]

/-- The finite average for arbitrary finite invariant measures, with both masses visible. -/
theorem hom_pci_sum (hB : HomPciHaar B) [IsFiniteMeasure μ] (hμ : HomPciInvariant X.act μ)
    {C : Type*} [Fintype C] {r : C → B} (hr : HomPciReps (Γ ⊔ P.π.range) r) :
    μ univ • ∑ c, homPciComponent P Xt X μt (r c) = (Fintype.card C * μt univ) • μ := by
  have hsum : (∑ c, homPciComponent P Xt X μt (r c)) univ = Fintype.card C * μt univ := by
    simp [Measure.finset_sum_apply, hom_pci_component_univ]
  have hfin : (Fintype.card C * μt univ : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
  haveI : IsFiniteMeasure (∑ c, homPciComponent P Xt X μt (r c)) :=
    ⟨by rw [hsum]; exact hfin.lt_top⟩
  haveI := Measure.smul_finite μ hfin
  haveI := Measure.smul_finite (∑ c, homPciComponent P Xt X μt (r c)) (measure_ne_top μ univ)
  refine hom_pci_chart_unique X hB (fun a => ?_) (fun a => ?_) ?_
  · rw [Measure.map_smul, hom_pci_sum_invariant P Xt X μt hBt hμt hr a]
  · rw [Measure.map_smul, hμ a]
  · rw [Measure.smul_apply, Measure.smul_apply, hsum, smul_eq_mul, smul_eq_mul, mul_comm]

end

variable {μt μ} [MeasurableMul Bt] [MeasurableMul B] (hn : HomPciNormalized Xt X μt μ)
include hn

/-- **The averaging identity of Theorem 14.4.**  The average over `Γ\B` of the normalized cover
measures is the normalized invariant measure.  `Γ π(Bt)` may have infinite index. -/
theorem hom_pci_average : μ.bind (homPciFamily P Xt X μt) = μ := by
  haveI := hn.prob_cover
  haveI := hn.prob_full
  rw [hom_pci_bind P Xt X μt μ hn.haar_cover hn.inv_cover hn.haar_full hn.inv_full,
    measure_univ, one_smul]

/-- The same identity for integrals, with the integrability of the inner integral. -/
theorem hom_pci_integral_aux {f : Q → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => ∫ t, f (homPciMap P Xt X (surjInv X.surj x) t) ∂μt) μ ∧
    ∫ x, f x ∂μ = ∫ x, (∫ t, f (homPciMap P Xt X (surjInv X.surj x) t) ∂μt) ∂μ := by
  haveI := hn.prob_cover
  haveI := hn.prob_full
  let κ : ProbabilityTheory.Kernel Q Q :=
    ⟨homPciFamily P Xt X μt, hom_pci_family_measurable P Xt X μt hn.haar_cover hn.inv_cover⟩
  haveI : ProbabilityTheory.IsMarkovKernel κ :=
    ⟨fun x => ⟨by change homPciComponent P Xt X μt _ univ = 1
                  rw [hom_pci_component_univ, measure_univ]⟩⟩
  have hb : (κ ∘ₖ ProbabilityTheory.Kernel.const Unit μ) () = μ :=
    Measure.comp_eq_comp_const_apply.symm.trans (hom_pci_average P Xt X hn)
  have hi : Integrable f ((κ ∘ₖ ProbabilityTheory.Kernel.const Unit μ) ()) := by rwa [hb]
  have hae : (fun x => ∫ y, f y ∂(κ x)) =ᵐ[μ]
      fun x => ∫ t, f (homPciMap P Xt X (surjInv X.surj x) t) ∂μt :=
    hi.ae_of_comp.mono fun x hx =>
      integral_map (hom_pci_map_measurable P Xt X _).aemeasurable hx.1
  refine ⟨hi.integral_comp.congr hae, ?_⟩
  calc ∫ x, f x ∂μ = ∫ x, f x ∂((κ ∘ₖ ProbabilityTheory.Kernel.const Unit μ) ()) := by rw [hb]
    _ = ∫ x, ∫ y, f y ∂(κ x) ∂μ := ProbabilityTheory.Kernel.integral_comp hi
    _ = _ := integral_congr_ae hae

theorem hom_pci_integral {f : Q → ℝ} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ x, (∫ t, f (homPciMap P Xt X (surjInv X.surj x) t) ∂μt) ∂μ :=
  (hom_pci_integral_aux P Xt X hn hf).2

theorem hom_pci_integrable_average {f : Q → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => ∫ t, f (homPciMap P Xt X (surjInv X.surj x) t) ∂μt) μ :=
  (hom_pci_integral_aux P Xt X hn hf).1

/-- **The finite case**, in the form required by `HomCoverMeasures.full_eq`: if `Γ π(Bt)` has
finite index, every coset has the weight one over the index. -/
theorem hom_pci_full_eq {C : Type*} [Fintype C] {r : C → B}
    (hr : HomPciReps (Γ ⊔ P.π.range) r) :
    μ = ∑ c, ((Fintype.card C : ℝ≥0)⁻¹) • μt.map (homPciMap P Xt X (r c)) := by
  haveI := hn.prob_cover
  haveI := hn.prob_full
  have h := hom_pci_sum P Xt X μt μ hn.haar_cover hn.inv_cover hn.haar_full hn.inv_full hr
  rw [measure_univ, measure_univ, one_smul, mul_one] at h
  have hC : Nonempty C := ⟨(hr 1).choose⟩
  have hc : (Fintype.card C : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h' : ∑ c, homPciComponent P Xt X μt (r c) = (Fintype.card C : ℝ≥0) • μ := by
    rw [h]; ext E _; simp [ENNReal.smul_def]
  change μ = ∑ c, ((Fintype.card C : ℝ≥0)⁻¹) • homPciComponent P Xt X μt (r c)
  rw [← Finset.smul_sum, h', smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **Tests of a fixed level.**  Let `p : Q → Q'` be unchanged by right translation by `K`, for
example `Γ\B → Γ\B/K`, and let finitely many `t c` represent `Γ π(Bt)\B/K` through the class
function `cls`.  Then the image measure is a finite average and the weight of a class is its
`μ`-mass.  Here `Γ π(Bt)` may have infinite index. -/
theorem hom_pci_level {Q' C : Type*} [MeasurableSpace Q'] [Fintype C] {p : Q → Q'}
    (hp : Measurable p) (K : Subgroup B) (hpK : ∀ x, ∀ k ∈ K, p (X.act x k) = p x)
    (cls : Q → C) (hcls : ∀ c, MeasurableSet (cls ⁻¹' {c})) (t : C → B)
    (ht : ∀ b, ∃ n ∈ Γ ⊔ P.π.range, ∃ k ∈ K, b = n * t (cls (X.q b)) * k) :
    μ.map p = ∑ c, (μ (cls ⁻¹' {c})).toNNReal • μt.map (p ∘ homPciMap P Xt X (t c)) := by
  haveI := hn.prob_cover
  haveI := hn.prob_full
  have hk := hom_pci_family_measurable P Xt X μt hn.haar_cover hn.inv_cover
  have hkey : ∀ x, ∀ E, MeasurableSet E → homPciFamily P Xt X μt x (p ⁻¹' E) =
      homPciComponent P Xt X μt (t (cls x)) (p ⁻¹' E) := by
    intro x E hE
    obtain ⟨b, rfl⟩ := X.surj x
    obtain ⟨n, hnN, k, hkK, hb⟩ := ht b
    have hpre : (fun y => X.act y k) ⁻¹' (p ⁻¹' E) = p ⁻¹' E := by
      ext y; simp only [mem_preimage, hpK y k hkK]
    rw [hom_pci_family_q P Xt X μt hn.haar_cover hn.inv_cover]
    conv_lhs => rw [hb, mul_assoc,
      hom_pci_component_coset P Xt X μt hn.haar_cover hn.inv_cover hnN,
      ← hom_pci_component_translate, map_apply (hom_pci_act_measurable X k) (hp hE), hpre]
  ext E hE
  conv_lhs => rw [map_apply hp hE, ← hom_pci_average P Xt X hn,
    bind_apply (hp hE) hk.aemeasurable]
  simp only [hkey _ E hE]
  letI : MeasurableSpace C := ⊤
  have hm : Measurable cls := measurable_to_countable' hcls
  rw [← lintegral_map (f := fun c => homPciComponent P Xt X μt (t c) (p ⁻¹' E))
    (measurable_of_finite _) hm, lintegral_fintype, Measure.finset_sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_apply hm (measurableSet_singleton c), Measure.smul_apply, ENNReal.smul_def,
    ENNReal.coe_toNNReal (measure_ne_top _ _), smul_eq_mul, mul_comm,
    map_apply (hp.comp (hom_pci_map_measurable P Xt X _)) hE, homPciComponent,
    map_apply (hom_pci_map_measurable P Xt X _) (hp hE)]
  rfl

omit [MeasurableMul Bt] [MeasurableMul B] in
theorem hom_pci_level_weight_sum {C : Type*} [Fintype C] (cls : Q → C)
    (hcls : ∀ c, MeasurableSet (cls ⁻¹' {c})) :
    ∑ c, ((μ (cls ⁻¹' {c})).toNNReal : ℝ) = 1 := by
  haveI := hn.prob_full
  letI : MeasurableSpace C := ⊤
  have hm : Measurable cls := measurable_to_countable' hcls
  have h : ∑ c, μ (cls ⁻¹' {c}) = 1 := by
    have h1 := lintegral_fintype (μ := μ.map cls) (fun _ => (1 : ℝ≥0∞))
    simp only [lintegral_const, one_mul, map_apply hm (measurableSet_singleton _),
      map_apply hm MeasurableSet.univ, preimage_univ, measure_univ] at h1
    exact h1.symm
  have h2 : ∑ c, (μ (cls ⁻¹' {c})).toNNReal = 1 := by
    rw [← ENNReal.toNNReal_sum fun c _ => measure_ne_top _ _, h]; rfl
  exact_mod_cast h2

end Average

/-! ## Multiplicity of the kernel and of the rational points -/

section Multiplicity

variable {Bt B : Type*} [Group Bt] [Group B] [MeasurableSpace Bt] [MeasurableSpace B]
  {Γt : Subgroup Bt} {Γ : Subgroup B}

/-- If `K` is normal, the index of `H` in `H K` is the index of `H ∩ K` in `K`. -/
theorem hom_pci_relindex_sup {G : Type*} [Group G] (H K : Subgroup G) [K.Normal] :
    H.relindex (H ⊔ K) = H.relindex K := by
  refine (Nat.card_congr (Equiv.ofBijective
    (Subgroup.quotientSubgroupOfEmbeddingOfLE H (le_sup_right : K ≤ H ⊔ K)) ⟨Embedding.injective _,
      fun x => ?_⟩)).symm
  obtain ⟨⟨n, hn⟩, rfl⟩ := QuotientGroup.mk_surjective x
  have hn' : n ∈ ((K ⊔ H : Subgroup G) : Set G) := by rwa [sup_comm]
  rw [Subgroup.normal_mul] at hn'
  obtain ⟨k, hk, h, hh, rfl⟩ := Set.mem_mul.mp hn'
  refine ⟨QuotientGroup.mk ⟨k, hk⟩, ?_⟩
  rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq]
  simpa [Subgroup.mem_subgroupOf] using hh

/-- The multiplicity of `Γt\Bt → Γ\B` over its image when it is finite.  By the convention for
`relindex` it is `0` when the index is infinite. -/
noncomputable def homPciDegree (P : HomPciCover Γt Γ) : ℕ := Γt.relindex (Γ.comap P.π)

/-- The multiplicity is the index of the rational points in the kernel, times the index of the
rational points that lift among all rational points of the image. -/
theorem hom_pci_degree (P : HomPciCover Γt Γ) :
    homPciDegree P = Γt.relindex P.π.ker * (Γt.map P.π).relindex (P.π.range ⊓ Γ) := by
  have h1 : Γt ≤ (Γt.map P.π).comap P.π := Subgroup.le_comap_map _ _
  have h2 : (Γt.map P.π).comap P.π ≤ Γ.comap P.π :=
    Subgroup.comap_mono (Subgroup.map_le_iff_le_comap.mpr P.rational)
  rw [homPciDegree, ← Subgroup.relindex_mul_relindex _ _ _ h1 h2, Subgroup.relindex_comap,
    Subgroup.map_comap_eq, Subgroup.comap_map_eq, hom_pci_relindex_sup]

/-- Comparison of the indices.  For finite quotients it compares the numbers of points.
If an index is infinite it is read as `0`, and the identity then carries no information. -/
theorem hom_pci_index (P : HomPciCover Γt Γ) :
    Γt.index * (Γ ⊔ P.π.range).index = homPciDegree P * Γ.index := by
  haveI := P.normal
  rw [homPciDegree, ← Subgroup.relindex_mul_index (show Γt ≤ Γ.comap P.π from P.rational),
    Subgroup.index_comap, mul_assoc, ← hom_pci_relindex_sup Γ P.π.range,
    Subgroup.relindex_mul_index le_sup_left]

theorem hom_pci_chart_card {B Q : Type*} [Group B] [MeasurableSpace B] [MeasurableSpace Q]
    {Γ : Subgroup B} (X : HomPciChart B Q Γ) : Nat.card Q = Γ.index := by
  have e : Quotient (QuotientGroup.rightRel Γ) ≃ Q := Equiv.ofBijective
    (Quotient.lift X.q fun a b h => (X.rel a b).mpr (QuotientGroup.rightRel_apply.mp h))
    ⟨by
      rintro ⟨a⟩ ⟨b⟩ h
      exact Quotient.sound (QuotientGroup.rightRel_apply.mpr ((X.rel a b).mp h)),
     fun x => by obtain ⟨a, rfl⟩ := X.surj x; exact ⟨Quotient.mk _ a, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel Γ)]
  rfl

theorem hom_pci_reps_card {B C : Type*} [Group B] {N : Subgroup B} {r : C → B}
    (hr : HomPciReps N r) : Nat.card C = N.index := by
  have e : C ≃ Quotient (QuotientGroup.rightRel N) := Equiv.ofBijective
    (fun c => Quotient.mk _ (r c))
    ⟨fun c d h => (hr (r d)).unique (QuotientGroup.rightRel_apply.mp (Quotient.exact h))
      (by simp only [mul_inv_cancel, one_mem]),
     by
      rintro ⟨b⟩
      obtain ⟨c, hc, _⟩ := hr b
      exact ⟨c, Quotient.sound (QuotientGroup.rightRel_apply.mpr hc)⟩⟩
  rw [Nat.card_congr e, Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel N)]
  rfl

theorem hom_pci_count_invariant {B Q : Type*} [Group B] [MeasurableSpace B] [MeasurableSpace Q]
    {Γ : Subgroup B} (X : HomPciChart B Q Γ) : HomPciInvariant X.act (count : Measure Q) := by
  intro b
  have hone : ∀ x, X.act x 1 = x := fun x => by
    obtain ⟨a, rfl⟩ := X.surj x; rw [X.act_q, mul_one]
  have hbij : Bijective fun x => X.act x b := bijective_iff_has_inverse.mpr
    ⟨fun x => X.act x b⁻¹, fun x => by simp [hom_pci_act_mul, hone],
      fun x => by simp [hom_pci_act_mul, hone]⟩
  ext E hE
  rw [map_apply (hom_pci_act_measurable X b) hE, count_apply (hom_pci_act_measurable X b hE),
    count_apply hE, encard_preimage_of_bijective hbij]

/-- **Counting measure on finite quotients.**  Without normalization the sum over the components
is the counting measure on `Γ\B` times the multiplicity `homPciDegree`. -/
theorem hom_pci_count {Qt Q C : Type*} [MeasurableSpace Qt] [MeasurableSpace Q] [Finite Qt]
    [Finite Q] [Fintype C] [MeasurableMul Bt] [MeasurableMul B] (P : HomPciCover Γt Γ)
    (Xt : HomPciChart Bt Qt Γt) (X : HomPciChart B Q Γ) (hBt : HomPciHaar Bt) (hB : HomPciHaar B)
    {r : C → B} (hr : HomPciReps (Γ ⊔ P.π.range) r) :
    ∑ c, (count : Measure Qt).map (homPciMap P Xt X (r c)) =
      homPciDegree P • (count : Measure Q) := by
  have hQ : Nonempty Q := ⟨X.q 1⟩
  have h := hom_pci_sum P Xt X count count hBt (hom_pci_count_invariant Xt) hB
    (hom_pci_count_invariant X) hr
  have hc1 : (count : Measure Q) univ = (Nat.card Q : ℝ≥0∞) := by
    rw [count_univ, ENat.card_eq_coe_natCard]; rfl
  have hc2 : (count : Measure Qt) univ = (Nat.card Qt : ℝ≥0∞) := by
    rw [count_univ, ENat.card_eq_coe_natCard]; rfl
  rw [hc1, hc2, hom_pci_chart_card X, hom_pci_chart_card Xt, ← Nat.card_eq_fintype_card,
    hom_pci_reps_card hr, ← Nat.cast_mul, mul_comm (Subgroup.index _), hom_pci_index,
    Nat.cast_mul, mul_comm (homPciDegree P : ℝ≥0∞), mul_smul] at h
  have h0 : (Γ.index : ℝ≥0∞) ≠ 0 := by
    rw [← hom_pci_chart_card X]; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  ext E hE
  have hE' := congrArg (fun m : Measure Q => m E) h
  simp only [Measure.smul_apply, smul_eq_mul] at hE'
  rw [Measure.smul_apply, nsmul_eq_mul]
  exact (ENNReal.mul_right_inj h0 (ENNReal.natCast_ne_top _)).mp hE'

/-- A cover measure of mass `k` gives `k` times the normalized measure, for the same weights.  So
the identity `full_eq` fails for every `k ≠ 1`, for example when a kernel of order `k` is
forgotten in the normalization. -/
theorem hom_pci_mass {Qt Q C : Type*} [MeasurableSpace Qt] [MeasurableSpace Q] [Fintype C]
    [MeasurableMul Bt] [MeasurableMul B] (P : HomPciCover Γt Γ) (Xt : HomPciChart Bt Qt Γt)
    (X : HomPciChart B Q Γ) {μt : Measure Qt} {μ : Measure Q} (hn : HomPciNormalized Xt X μt μ)
    {r : C → B} (hr : HomPciReps (Γ ⊔ P.π.range) r) (k : ℝ≥0) :
    (∑ c, ((Fintype.card C : ℝ≥0)⁻¹) • (k • μt).map (homPciMap P Xt X (r c)) = k • μ) ∧
      (μ = ∑ c, ((Fintype.card C : ℝ≥0)⁻¹) • (k • μt).map (homPciMap P Xt X (r c)) ↔ k = 1) := by
  have h1 : ∑ c, ((Fintype.card C : ℝ≥0)⁻¹) • (k • μt).map (homPciMap P Xt X (r c)) = k • μ := by
    conv_rhs => rw [hom_pci_full_eq P Xt X hn hr, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Measure.map_smul, smul_comm]
  refine ⟨h1, ?_⟩
  rw [h1]
  refine ⟨fun h => ?_, fun h => by rw [h, one_smul]⟩
  haveI := hn.prob_full
  have hu := congrArg (fun m : Measure Q => m univ) h
  simp only [Measure.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  exact_mod_cast hu.symm

end Multiplicity

/-! ## Construction of `HomCoverMeasures` and the limits -/

section Sigma

variable {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)]

theorem hom_pci_sigma_mk {I : Type*} {Z : I → Type*} [∀ i, MeasurableSpace (Z i)] (i : I) :
    Measurable (Sigma.mk i : Z i → Sigma Z) := fun _ hs =>
  MeasurableSpace.measurableSet_iInf.mp hs i

theorem hom_pci_sigma_measurable {I W : Type*} {Z : I → Type*} [∀ i, MeasurableSpace (Z i)]
    [MeasurableSpace W] {f : Sigma Z → W} (hf : ∀ i, Measurable fun z => f ⟨i, z⟩) :
    Measurable f := fun _ hs => MeasurableSpace.measurableSet_iInf.mpr fun i => hf i hs

/-- `HomCoverMeasures` for spaces that vary with the index.  The common chart is the disjoint
union: the quotient at the index `i` is the `i`-th piece of `Σ i, Y i`, a component is a pair
`⟨i, c⟩`, and each component has its own copy of the cover quotient.  The equation `h` is an
argument; `homPciCoverMeasures` and `homPciLevelMeasures` supply it by proof. -/
noncomputable def homPciAssemble {C Yt : ℕ → Type*} [∀ i, Fintype (C i)]
    [∀ i, MeasurableSpace (Yt i)] (w : ∀ i, C i → ℝ≥0) (j : ∀ i, C i → Yt i → Y i)
    (hj : ∀ i c, Measurable (j i c)) (μt : ∀ i, Measure (Yt i)) (μ : ∀ i, Measure (Y i))
    (h : ∀ i, μ i = ∑ c, w i c • (μt i).map (j i c)) (hw : ∀ i, ∑ c, (w i c : ℝ) = 1) :
    HomCoverMeasures (Σ i, C i) (Σ i, Y i) (Σ k : (Σ i, C i), Yt k.1) where
  components i := Finset.univ.map (Embedding.sigmaMk i)
  weight _ k := w k.1 k.2
  source _ k := (μt k.1).map (Sigma.mk k)
  projection _ _ x := ⟨x.1.1, j x.1.1 x.1.2 x.2⟩
  full i := (μ i).map (Sigma.mk i)
  measurable_projection _ _ :=
    hom_pci_sigma_measurable fun k => (hom_pci_sigma_mk k.1).comp (hj k.1 k.2)
  full_eq i := by
    have hp : Measurable fun x : (Σ k : (Σ i, C i), Yt k.1) =>
        (⟨x.1.1, j x.1.1 x.1.2 x.2⟩ : Σ i, Y i) :=
      hom_pci_sigma_measurable fun k => (hom_pci_sigma_mk k.1).comp (hj k.1 k.2)
    rw [Finset.sum_map]
    conv_lhs => rw [h i]
    ext E hE
    have hE' := hom_pci_sigma_mk i hE
    rw [map_apply (hom_pci_sigma_mk i) hE, Measure.finset_sum_apply, Measure.finset_sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Measure.smul_apply, Embedding.sigmaMk_apply]
    rw [map_map hp (hom_pci_sigma_mk _), map_apply (hj i c) hE',
      map_apply (hp.comp (hom_pci_sigma_mk _)) hE]
    rfl
  weight_sum i := by rw [Finset.sum_map]; exact hw i

/-- The sequential limit for the assembled measures, stated on the original spaces. -/
theorem hom_pci_assemble_tendsto {C Yt : ℕ → Type*} [∀ i, Fintype (C i)]
    [∀ i, MeasurableSpace (Yt i)] (w : ∀ i, C i → ℝ≥0) (j : ∀ i, C i → Yt i → Y i)
    (hj : ∀ i c, Measurable (j i c)) (μt : ∀ i, Measure (Yt i)) (μ : ∀ i, Measure (Y i))
    (h : ∀ i, μ i = ∑ c, w i c • (μt i).map (j i c)) (hw : ∀ i, ∑ c, (w i c : ℝ) = 1)
    {f : ∀ i, Y i → ℝ} {m : ℝ} (hfm : ∀ i, Measurable (f i))
    (hf : ∀ i c, Integrable (f i) ((μt i).map (j i c)))
    (hseq : ∀ σ : ∀ i, C i,
      Tendsto (fun i => ∫ t, f i (j i (σ i) t) ∂μt i) atTop (𝓝 m)) :
    Tendsto (fun i => ∫ x, f i x ∂μ i) atTop (𝓝 m) := by
  let D := homPciAssemble w j hj μt μ h hw
  let F : (Σ i, Y i) → ℝ := fun x => f x.1 x.2
  have hF : Measurable F := hom_pci_sigma_measurable (Z := Y) (f := F) hfm
  have hsrc : ∀ i c, (D.source i ⟨i, c⟩).map (D.projection i ⟨i, c⟩) =
      ((μt i).map (j i c)).map (Sigma.mk i) := fun i c => by
    change ((μt i).map (Sigma.mk (β := fun k : (Σ i, C i) => Yt k.1) ⟨i, c⟩)).map
      (D.projection i ⟨i, c⟩) = _
    rw [map_map (D.measurable_projection i ⟨i, c⟩) (hom_pci_sigma_mk _),
      map_map (hom_pci_sigma_mk i) (hj i c)]
    rfl
  have ht := hom_cover_period_tendsto_of_sequential D (fun _ => F) m ?_
    (fun _ => hF.stronglyMeasurable) ?_
  · convert ht using 1
    ext i
    exact (integral_map (hom_pci_sigma_mk i).aemeasurable hF.aestronglyMeasurable).symm
  · intro i k hk
    obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hk
    rw [Embedding.sigmaMk_apply, hsrc]
    exact (integrable_map_measure hF.aestronglyMeasurable
      (hom_pci_sigma_mk i).aemeasurable).mpr (hf i c)
  · intro σ hσ
    have hσ' : ∀ i, ∃ c, (⟨i, c⟩ : Σ i, C i) = σ i := fun i => by
      obtain ⟨c, _, hc⟩ := Finset.mem_map.mp (hσ i)
      exact ⟨c, hc⟩
    choose τ hτ using hσ'
    convert hseq τ using 1
    ext i
    rw [← hτ i]
    exact integral_map (hom_pci_sigma_mk _).aemeasurable
      (hF.comp (D.measurable_projection i ⟨i, τ i⟩)).aestronglyMeasurable

end Sigma

section Family

variable {Bt B Qt Q : ℕ → Type*} [∀ i, Group (Bt i)] [∀ i, Group (B i)]
  [∀ i, MeasurableSpace (Bt i)] [∀ i, MeasurableSpace (B i)] [∀ i, MeasurableSpace (Qt i)]
  [∀ i, MeasurableSpace (Q i)] [∀ i, MeasurableMul (Bt i)] [∀ i, MeasurableMul (B i)]
  {Γt : ∀ i, Subgroup (Bt i)} {Γ : ∀ i, Subgroup (B i)}
  (P : ∀ i, HomPciCover (Γt i) (Γ i)) (Xt : ∀ i, HomPciChart (Bt i) (Qt i) (Γt i))
  (X : ∀ i, HomPciChart (B i) (Q i) (Γ i)) {μt : ∀ i, Measure (Qt i)} {μ : ∀ i, Measure (Q i)}
  (hn : ∀ i, HomPciNormalized (Xt i) (X i) (μt i) (μ i))

theorem hom_pci_weight_sum {B C : Type*} [Group B] [Fintype C] {N : Subgroup B} {r : C → B}
    (hr : HomPciReps N r) : ∑ _c : C, (((Fintype.card C : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 := by
  haveI : Nonempty C := ⟨(hr 1).choose⟩
  simp

/-- **`HomCoverMeasures` from the group data**, when every `Γ i · π(Bt i)` has finite index.  All
groups, quotients and component sets may vary.  `full_eq` is proved by `hom_pci_full_eq`. -/
noncomputable def homPciCoverMeasures {C : ℕ → Type*} [∀ i, Fintype (C i)] {r : ∀ i, C i → B i}
    (hr : ∀ i, HomPciReps (Γ i ⊔ (P i).π.range) (r i)) :
    HomCoverMeasures (Σ i, C i) (Σ i, Q i) (Σ k : (Σ i, C i), Qt k.1) :=
  homPciAssemble (fun i _ => (Fintype.card (C i) : ℝ≥0)⁻¹)
    (fun i c => homPciMap (P i) (Xt i) (X i) (r i c))
    (fun i _ => hom_pci_map_measurable (P i) (Xt i) (X i) _) μt μ
    (fun i => hom_pci_full_eq (P i) (Xt i) (X i) (hn i) (hr i))
    (fun i => hom_pci_weight_sum (hr i))

/-- The instance for tests of a level, which may vary with the index. -/
noncomputable def homPciLevelMeasures {C Q' : ℕ → Type*} [∀ i, Fintype (C i)]
    [∀ i, MeasurableSpace (Q' i)] (p : ∀ i, Q i → Q' i) (hp : ∀ i, Measurable (p i))
    (K : ∀ i, Subgroup (B i)) (hpK : ∀ i x, ∀ k ∈ K i, p i ((X i).act x k) = p i x)
    (cls : ∀ i, Q i → C i) (hcls : ∀ i c, MeasurableSet (cls i ⁻¹' {c})) (t : ∀ i, C i → B i)
    (ht : ∀ i b, ∃ n ∈ Γ i ⊔ (P i).π.range, ∃ k ∈ K i, b = n * t i (cls i ((X i).q b)) * k) :
    HomCoverMeasures (Σ i, C i) (Σ i, Q' i) (Σ k : (Σ i, C i), Qt k.1) :=
  homPciAssemble (fun i c => (μ i (cls i ⁻¹' {c})).toNNReal)
    (fun i c => p i ∘ homPciMap (P i) (Xt i) (X i) (t i c))
    (fun i _ => (hp i).comp (hom_pci_map_measurable (P i) (Xt i) (X i) _)) μt
    (fun i => (μ i).map (p i))
    (fun i => hom_pci_level (P i) (Xt i) (X i) (hn i) (hp i) (K i) (hpK i) (cls i) (hcls i)
      (t i) (ht i))
    (fun i => hom_pci_level_weight_sum (Xt i) (X i) (hn i) (cls i) (hcls i))

include hn in
/-- Finite index: convergence for every choice of a representative at each index gives
convergence of the full integrals. -/
theorem hom_pci_tendsto_finite {C : ℕ → Type*} [∀ i, Fintype (C i)] {r : ∀ i, C i → B i}
    (hr : ∀ i, HomPciReps (Γ i ⊔ (P i).π.range) (r i)) {f : ∀ i, Q i → ℝ} {m : ℝ}
    (hfm : ∀ i, Measurable (f i)) (hf : ∀ i, Integrable (f i) (μ i))
    (hseq : ∀ σ : ∀ i, C i, Tendsto (fun i =>
      ∫ t, f i (homPciMap (P i) (Xt i) (X i) (r i (σ i)) t) ∂μt i) atTop (𝓝 m)) :
    Tendsto (fun i => ∫ x, f i x ∂μ i) atTop (𝓝 m) := by
  refine hom_pci_assemble_tendsto (fun i _ => (Fintype.card (C i) : ℝ≥0)⁻¹)
    (fun i c => homPciMap (P i) (Xt i) (X i) (r i c))
    (fun i _ => hom_pci_map_measurable (P i) (Xt i) (X i) _) μt μ
    (fun i => hom_pci_full_eq (P i) (Xt i) (X i) (hn i) (hr i))
    (fun i => hom_pci_weight_sum (hr i)) hfm (fun i c => ?_) hseq
  have h := hf i
  rw [hom_pci_full_eq (P i) (Xt i) (X i) (hn i) (hr i), integrable_finset_sum_measure] at h
  haveI : Nonempty (C i) := ⟨c⟩
  have h1 := (h c (Finset.mem_univ c)).smul_measure_nnreal (c := (Fintype.card (C i) : ℝ≥0))
  rwa [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul] at h1

include hn in
/-- **The last step of Theorem 14.4, without a finiteness condition.**  If the cover integrals
converge along every sequence of translates `σ i ∈ B i`, then the full integrals converge. -/
theorem hom_pci_tendsto {f : ∀ i, Q i → ℝ} {m : ℝ} (hf : ∀ i, Integrable (f i) (μ i))
    (hseq : ∀ σ : ∀ i, B i, Tendsto (fun i =>
      ∫ t, f i (homPciMap (P i) (Xt i) (X i) (σ i) t) ∂μt i) atTop (𝓝 m)) :
    Tendsto (fun i => ∫ x, f i x ∂μ i) atTop (𝓝 m) := by
  classical
  set a : ∀ i, B i → ℝ := fun i b => ∫ t, f i (homPciMap (P i) (Xt i) (X i) b t) ∂μt i
  have hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ b, |a i b - m| ≤ ε := by
    intro ε hε
    let σ : ∀ i, B i := fun i => if h : ∃ b, ε < |a i b - m| then h.choose else 1
    filter_upwards [(Metric.tendsto_nhds.mp (hseq σ)) ε hε] with i hi b
    by_contra hb
    have h : ∃ b, ε < |a i b - m| := ⟨b, not_le.mp hb⟩
    have hs : σ i = h.choose := dif_pos h
    rw [Real.dist_eq] at hi
    change |a i (σ i) - m| < ε at hi
    rw [hs] at hi
    exact lt_asymm hi h.choose_spec
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hu (ε / 2) (half_pos hε)] with i hi
  haveI := (hn i).prob_full
  have hbd := norm_integral_le_of_norm_le_const (μ := μ i)
    (f := fun x => a i (surjInv (X i).surj x) - m) (Eventually.of_forall fun x => hi _)
  have hint := hom_pci_integral (P i) (Xt i) (X i) (hn i) (hf i)
  change _ = ∫ x, a i (surjInv (X i).surj x) ∂μ i at hint
  rw [Real.dist_eq, hint]
  by_cases hI : Integrable (fun x => a i (surjInv (X i).surj x)) (μ i)
  · rw [integral_sub hI (integrable_const m)] at hbd
    simp only [integral_const, measureReal_univ_eq_one, one_smul, mul_one, smul_eq_mul, one_mul,
      Real.norm_eq_abs] at hbd
    exact lt_of_le_of_lt hbd (half_lt_self hε)
  · exact absurd (hom_pci_integrable_average (P i) (Xt i) (X i) (hn i) (hf i)) hI

end Family

/-! ## The period functional -/

theorem hom_pci_integrable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} {M : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) : Integrable f μ :=
  ⟨hf.aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := M) (Eventually.of_forall hM)⟩

section Period

variable {G A H Bt Qt Q : Type*} [Group G] [Group H] [AddCommGroup A] [Group Bt]
  [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace Bt] [MeasurableSpace Qt]
  [MeasurableSpace Q] (ι : H →* G) (L : H →* Multiplicative A) {Γt : Subgroup Bt}
  {Γ : Subgroup L.ker} (P : HomPciCover Γt Γ) (Xt : HomPciChart Bt Qt Γt)
  (X : HomPciChart L.ker Q Γ) {s : Q → L.ker} {st : Qt → Bt} (hs : RightInverse s X.q)
  (hst : RightInverse st Xt.q) {Ψ : G → ℝ} (hΨ : ∀ γ ∈ Γ, ∀ g, Ψ (ι γ.val * g) = Ψ g)

omit [MeasurableSpace G] in
include hs hst hΨ in
/-- The component at `b` of the period at `g` is the simply connected period at `ι b * g`. -/
theorem hom_pci_period_component (b : L.ker) (g : G) (t : Qt) :
    Ψ (ι (s (homPciMap P Xt X b t)).val * g) = Ψ (ι (P.π (st t)).val * (ι b.val * g)) := by
  have h : X.q (s (homPciMap P Xt X b t)) = X.q (P.π (st t) * b) := by
    rw [hs, ← hom_pci_map_q P Xt X b, hst]
  rw [hom_period_descends ι L Γ Ψ (fun h h' e => (X.rel h h').mp e) hΨ _ _ h g,
    Subgroup.coe_mul, map_mul, mul_assoc]

include hs hΨ in
/-- The integrand of the period is measurable for every section, also a nonmeasurable one. -/
theorem hom_pci_period_measurable [MeasurableMul G] (hι : Measurable ι) (hm : Measurable Ψ)
    (g : G) : Measurable fun x => Ψ (ι (s x).val * g) := by
  refine hom_pci_descend X ?_
  have h : (fun x => Ψ (ι (s x).val * g)) ∘ X.q = fun h : L.ker => Ψ (ι h.val * g) := by
    funext h
    exact hom_period_descends ι L Γ Ψ (fun h h' e => (X.rel h h').mp e) hΨ _ _ (hs (X.q h)) g
  rw [h]
  exact hm.comp ((hι.comp measurable_subtype_coe).mul_const g)

end Period

section PeriodLimit

variable {G A : Type*} {H Bt Qt Q : ℕ → Type*} [Group G] [∀ i, Group (H i)] [AddCommGroup A]
  [∀ i, Group (Bt i)] [MeasurableSpace G] [MeasurableMul G] [∀ i, MeasurableSpace (H i)]
  [∀ i, MeasurableSpace (Bt i)] [∀ i, MeasurableSpace (Qt i)] [∀ i, MeasurableSpace (Q i)]
  (ι : ∀ i, H i →* G) (L : ∀ i, H i →* Multiplicative A) [∀ i, MeasurableMul (Bt i)]
  [∀ i, MeasurableMul (L i).ker] {Γt : ∀ i, Subgroup (Bt i)} {Γ : ∀ i, Subgroup (L i).ker}
  (P : ∀ i, HomPciCover (Γt i) (Γ i)) (Xt : ∀ i, HomPciChart (Bt i) (Qt i) (Γt i))
  (X : ∀ i, HomPciChart (L i).ker (Q i) (Γ i)) {μt : ∀ i, Measure (Qt i)}
  {μ : ∀ i, Measure (Q i)} (hn : ∀ i, HomPciNormalized (Xt i) (X i) (μt i) (μ i))
  {s : ∀ i, Q i → (L i).ker} {st : ∀ i, Qt i → Bt i} (hs : ∀ i, RightInverse (s i) (X i).q)
  (hst : ∀ i, RightInverse (st i) (Xt i).q) {Ψ : G → ℝ} {M : ℝ} (hι : ∀ i, Measurable (ι i))
  (hm : Measurable Ψ) (hM : ∀ g, |Ψ g| ≤ M)
  (hΨ : ∀ i, ∀ γ ∈ Γ i, ∀ g, Ψ (ι i γ.val * g) = Ψ g) (g : ℕ → G) {m : ℝ}
include hn hs hst hι hm hM hΨ

/-- **The averaging step of Theorem 14.4.**  The groups, covers and quotients vary with `i`.  If
the simply connected periods at `h_i g_i` tend to `m` for every sequence of `h_i` in the
logarithm kernels, then the full periods at `g_i` tend to `m`.  The hypothesis `hseq` is the
output of the equidistribution theorem for the covers; it is not proved here. -/
theorem hom_pci_homPeriod_tendsto
    (hseq : ∀ σ : ∀ i, (L i).ker, Tendsto (fun i =>
      ∫ t, Ψ (ι i ((P i).π (st i t)).val * (ι i (σ i).val * g i)) ∂μt i) atTop (𝓝 m)) :
    Tendsto (fun i => homPeriod (ι i) (L i) (μ i) (s i) Ψ (g i)) atTop (𝓝 m) := by
  refine hom_pci_tendsto P Xt X hn (f := fun i x => Ψ (ι i (s i x).val * g i)) (fun i => ?_)
    fun σ => ?_
  · haveI := (hn i).prob_full
    exact hom_pci_integrable (hom_pci_period_measurable (ι i) (L i) (X i) (hs i) (hΨ i) (hι i)
      hm (g i)) fun x => hM _
  · simpa only [hom_pci_period_component (ι _) (L _) (P _) (Xt _) (X _) (hs _) (hst _) (hΨ _)]
      using hseq σ

/-- The same step through `HomCoverMeasures`, when every `Γ i · π(Bt i)` has finite index.  Only
sequences of chosen representatives occur in the hypothesis. -/
theorem hom_pci_homPeriod_tendsto_finite {C : ℕ → Type*} [∀ i, Fintype (C i)]
    {r : ∀ i, C i → (L i).ker} (hr : ∀ i, HomPciReps (Γ i ⊔ (P i).π.range) (r i))
    (hseq : ∀ σ : ∀ i, C i, Tendsto (fun i =>
      ∫ t, Ψ (ι i ((P i).π (st i t)).val * (ι i (r i (σ i)).val * g i)) ∂μt i) atTop (𝓝 m)) :
    Tendsto (fun i => homPeriod (ι i) (L i) (μ i) (s i) Ψ (g i)) atTop (𝓝 m) := by
  have hfm := fun i => hom_pci_period_measurable (ι i) (L i) (X i) (hs i) (hΨ i) (hι i) hm (g i)
  refine hom_pci_tendsto_finite P Xt X hn hr (f := fun i x => Ψ (ι i (s i x).val * g i)) hfm
    (fun i => ?_) fun σ => ?_
  · haveI := (hn i).prob_full
    exact hom_pci_integrable (hfm i) fun x => hM _
  · simpa only [hom_pci_period_component (ι _) (L _) (P _) (Xt _) (X _) (hs _) (hst _) (hΨ _)]
      using hseq σ

end PeriodLimit

/-! ## Fixed spaces: common charts -/

/-- Transport of a chart along a measurable equivalence.  This is the identification of a varying
quotient `Γ\B` with a fixed space. -/
def homPciTransport {B Q Q₀ : Type*} [Group B] [MeasurableSpace B] [MeasurableSpace Q]
    [MeasurableSpace Q₀] {Γ : Subgroup B} (X : HomPciChart B Q Γ) (e : Q ≃ᵐ Q₀) :
    HomPciChart B Q₀ Γ where
  q := e ∘ X.q
  act x b := e (X.act (e.symm x) b)
  surj := e.surjective.comp X.surj
  rel a b := by rw [comp_apply, comp_apply, e.injective.eq_iff, X.rel]
  act_q a b := by simp [X.act_q]
  measurable_q := e.measurable.comp X.measurable_q
  measurable_act := e.measurable.comp (X.measurable_act.comp
    ((e.symm.measurable.comp measurable_fst).prodMk measurable_snd))
  descend E h := by
    have := X.descend (e ⁻¹' E) h
    exact e.measurableSet_preimage.mp this

section Common

variable {Bt B Qt Q C : Type*} [Group Bt] [Group B] [MeasurableSpace Bt] [MeasurableSpace B]
  [MeasurableSpace Qt] [MeasurableSpace Q] [MeasurableMul Bt] [MeasurableMul B]

/-- `HomCoverMeasures` on fixed groups and fixed spaces.  The subgroups, the cover maps, the charts,
the component sets and the representatives may vary with the index. -/
noncomputable def homPciCommonMeasures {Γt : ℕ → Subgroup Bt} {Γ : ℕ → Subgroup B}
    (P : ∀ i, HomPciCover (Γt i) (Γ i)) (Xt : ∀ i, HomPciChart Bt Qt (Γt i))
    (X : ∀ i, HomPciChart B Q (Γ i)) {μt : ℕ → Measure Qt} {μ : ℕ → Measure Q}
    (hn : ∀ i, HomPciNormalized (Xt i) (X i) (μt i) (μ i)) (S : ℕ → Finset C) (r : ℕ → C → B)
    (hr : ∀ i, HomPciReps (Γ i ⊔ (P i).π.range) fun c : S i => r i c) :
    HomCoverMeasures C Q Qt where
  components := S
  weight i _ := ((S i).card : ℝ≥0)⁻¹
  source i _ := μt i
  projection i c := homPciMap (P i) (Xt i) (X i) (r i c)
  full := μ
  measurable_projection i _ := hom_pci_map_measurable (P i) (Xt i) (X i) _
  full_eq i := by
    have h := hom_pci_full_eq (P i) (Xt i) (X i) (hn i) (hr i)
    rw [Fintype.card_coe] at h
    exact h.trans (Finset.sum_coe_sort (S i) fun c =>
      (((S i).card : ℝ≥0)⁻¹) • (μt i).map (homPciMap (P i) (Xt i) (X i) (r i c)))
  weight_sum i := by
    have h := hom_pci_weight_sum (hr i)
    rw [Fintype.card_coe] at h
    exact (Finset.sum_coe_sort (S i) fun _ => (((S i).card : ℝ≥0)⁻¹ : ℝ≥0).toReal).symm.trans h

/-- Application of `homPeriod_tendsto_of_cover_sequential` with the constructed measures. -/
theorem hom_pci_common_homPeriod_tendsto {G H A : Type*} [Group G] [Group H] [AddCommGroup A]
    [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace H] (ι : H →* G)
    (L : H →* Multiplicative A) [MeasurableMul L.ker] {Γt : ℕ → Subgroup Bt}
    {Γ : ℕ → Subgroup L.ker} (P : ∀ i, HomPciCover (Γt i) (Γ i))
    (Xt : ∀ i, HomPciChart Bt Qt (Γt i)) (X : ∀ i, HomPciChart L.ker Q (Γ i))
    {μt : ℕ → Measure Qt} {μ : ℕ → Measure Q}
    (hn : ∀ i, HomPciNormalized (Xt i) (X i) (μt i) (μ i)) (S : ℕ → Finset C)
    (r : ℕ → C → L.ker) (hr : ∀ i, HomPciReps (Γ i ⊔ (P i).π.range) fun c : S i => r i c)
    {s : ℕ → Q → L.ker} {st : ℕ → Qt → Bt} (hs : ∀ i, RightInverse (s i) (X i).q)
    (hst : ∀ i, RightInverse (st i) (Xt i).q) {Ψ : G → ℝ} {M : ℝ} (hι : Measurable ι)
    (hm : Measurable Ψ) (hM : ∀ g, |Ψ g| ≤ M)
    (hΨ : ∀ i, ∀ γ ∈ Γ i, ∀ g, Ψ (ι γ.val * g) = Ψ g) (g : ℕ → G) {m : ℝ}
    (hseq : ∀ σ : ℕ → C, (∀ i, σ i ∈ S i) → Tendsto (fun i =>
      ∫ t, Ψ (ι ((P i).π (st i t)).val * (ι (r i (σ i)).val * g i)) ∂μt i) atTop (𝓝 m)) :
    Tendsto (fun i => homPeriod ι L (μ i) (s i) Ψ (g i)) atTop (𝓝 m) := by
  have hfm := fun i => hom_pci_period_measurable ι L (X i) (hs i) (hΨ i) hι hm (g i)
  refine homPeriod_tendsto_of_cover_sequential ι L (homPciCommonMeasures P Xt X hn S r hr) μ s
    (fun _ => Ψ) g m (fun _ => rfl) (fun i c _ => ?_) (fun i => (hfm i).stronglyMeasurable)
    fun σ hσ => ?_
  · haveI := (hn i).prob_cover
    haveI : IsFiniteMeasure ((μt i).map (homPciMap (P i) (Xt i) (X i) (r i c))) :=
      ⟨by rw [map_apply (hom_pci_map_measurable _ _ _ _) MeasurableSet.univ]
          exact measure_lt_top _ _⟩
    have h : Integrable (fun x => Ψ (ι (s i x).val * g i))
        ((μt i).map (homPciMap (P i) (Xt i) (X i) (r i c))) :=
      hom_pci_integrable (hfm i) fun x => hM _
    exact h
  · have h := hseq σ hσ
    simp only [← hom_pci_period_component ι L (P _) (Xt _) (X _) (hs _) (hst _) (hΨ _)] at h
    exact h

end Common

/-! ## Compact groups -/

/-- The Haar probability measure of a compact group is right-invariant. -/
theorem hom_pci_compact_right {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [MeasurableSpace B] [BorelSpace B] :
    (haarMeasure (⊤ : TopologicalSpace.PositiveCompacts B)).IsMulRightInvariant := by
  refine ⟨fun b => ?_⟩
  set ν := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts B)
  have h1 : ν univ = 1 := haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts B))
  have h := isMulInvariant_eq_smul_of_compactSpace (ν.map fun x => x * b) ν
  have hu := congrArg (fun m : Measure B => m univ) h
  simp only [map_apply (measurable_mul_const b) MeasurableSet.univ, preimage_univ, h1,
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  rw [h]
  ext E _
  rw [Measure.smul_apply, ENNReal.smul_def, ← hu, one_smul]

/-- The normalized measure on `Γ\B` for a compact group `B`. -/
noncomputable def homPciCompact {B Q : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Q] {Γ : Subgroup B}
    (X : HomPciChart B Q Γ) : Measure Q :=
  (haarMeasure (⊤ : TopologicalSpace.PositiveCompacts B)).map X.q

/-- For compact groups all premises on the measures hold. -/
theorem hom_pci_compact_normalized {Bt B Qt Q : Type*} [Group Bt] [TopologicalSpace Bt]
    [IsTopologicalGroup Bt] [CompactSpace Bt] [SecondCountableTopology Bt] [MeasurableSpace Bt]
    [BorelSpace Bt] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
    [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Qt]
    [MeasurableSpace Q] {Γt : Subgroup Bt} {Γ : Subgroup B} (Xt : HomPciChart Bt Qt Γt)
    (X : HomPciChart B Q Γ) : HomPciNormalized Xt X (homPciCompact Xt) (homPciCompact X) := by
  haveI := hom_pci_compact_right (B := Bt)
  haveI := hom_pci_compact_right (B := B)
  exact
    { haar_cover := hom_pci_haar Bt
      haar_full := hom_pci_haar B
      prob_cover := ⟨by
        rw [homPciCompact, map_apply Xt.measurable_q MeasurableSet.univ, preimage_univ]
        exact haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Bt))⟩
      prob_full := ⟨by
        rw [homPciCompact, map_apply X.measurable_q MeasurableSet.univ, preimage_univ]
        exact haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts B))⟩
      inv_cover := hom_pci_map_invariant Xt _
      inv_full := hom_pci_map_invariant X _ }

/-! ## Example: power maps on the circle with a finite component group -/

theorem hom_pci_discrete_group (B : Type*) [Group B] [TopologicalSpace B] [DiscreteTopology B] :
    IsTopologicalGroup B where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

section CircleExample

theorem hom_pci_circle_coe : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val

theorem hom_pci_circle_coe_pow (z : Circle) (n : ℕ) : ((z ^ n : Circle) : ℂ) = (z : ℂ) ^ n :=
  map_pow Circle.coeHom z n

theorem hom_pci_exp_pow (k : ℕ) (x : ℝ) : Circle.exp x ^ k = Circle.exp (k * x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← Circle.exp_add]; congr 1; push_cast; ring

/-- Roots on the circle. -/
theorem hom_pci_circle_root {n : ℕ} (hn : 0 < n) (z : Circle) : ∃ w : Circle, w ^ n = z :=
  ⟨Circle.exp (Complex.arg z / n), by
    rw [hom_pci_exp_pow, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), Circle.exp_arg]⟩

variable (F : Type*) [Group F]

/-- The rational subgroup `{±1} × 1` of `Circle × F`. -/
noncomputable def homPciSign : Subgroup (Circle × F) :=
  ((powMonoidHom 2 : Circle →* Circle).prodMap (MonoidHom.id F)).ker

theorem hom_pci_sign_mem (b : Circle × F) : b ∈ homPciSign F ↔ b.1 ^ 2 = 1 ∧ b.2 = 1 := by
  simp [homPciSign, MonoidHom.mem_ker, Prod.ext_iff]

theorem hom_pci_sign_closed [TopologicalSpace F] [DiscreteTopology F] :
    IsClosed (homPciSign F : Set (Circle × F)) := by
  have h : (homPciSign F : Set (Circle × F)) = (fun b => (b.1 ^ 2, b.2)) ⁻¹' {(1, 1)} := by
    ext b
    simp [hom_pci_sign_mem, Prod.ext_iff]
  rw [h]
  exact isClosed_singleton.preimage ((continuous_fst.pow 2).prodMk continuous_snd)

variable [MeasurableSpace F] [MeasurableSpace Circle] [BorelSpace Circle]

/-- The cover `z ↦ (z ^ n, 1)` of `Circle × F`, with trivial rational subgroup upstairs. -/
noncomputable def homPciPower (n : ℕ) : HomPciCover (⊥ : Subgroup Circle) (homPciSign F) where
  π := (powMonoidHom n).prod 1
  measurable_π := (continuous_pow n).measurable.prodMk measurable_const
  rational γ hγ := by rw [Subgroup.mem_bot.mp hγ, map_one]; exact one_mem _
  normal := ⟨by
    rintro _ ⟨z, rfl⟩ ⟨w, c⟩
    exact ⟨z, by ext <;> simp [mul_comm w]⟩⟩

theorem hom_pci_circle_range {n : ℕ} (hn : 0 < n) (b : Circle × F) :
    b ∈ homPciSign F ⊔ (homPciPower F n).π.range ↔ b.2 = 1 := by
  constructor
  · intro h
    have hle : homPciSign F ⊔ (homPciPower F n).π.range ≤ (MonoidHom.snd Circle F).ker := by
      refine sup_le (fun b hb => ((hom_pci_sign_mem F b).mp hb).2) ?_
      rintro _ ⟨z, rfl⟩
      rfl
    exact hle h
  · intro h
    obtain ⟨w, hw⟩ := hom_pci_circle_root hn b.1
    exact Subgroup.mem_sup_right ⟨w, Prod.ext hw h.symm⟩

/-- The component group is `F`. -/
theorem hom_pci_circle_reps {n : ℕ} (hn : 0 < n) :
    HomPciReps (homPciSign F ⊔ (homPciPower F n).π.range) fun c : F => ((1 : Circle), c) := by
  intro b
  exact ⟨b.2, (hom_pci_circle_range F hn _).mpr (mul_inv_cancel b.2), fun c hc =>
    (mul_inv_eq_one.mp ((hom_pci_circle_range F hn _).mp hc)).symm⟩

/-- For `n ≥ 2` and nontrivial `F` the cover is neither injective nor surjective. -/
theorem hom_pci_circle_nontrivial [Nontrivial F] {n : ℕ} (hn : 2 ≤ n) :
    ¬ Injective (homPciPower F n).π ∧ ¬ Surjective (homPciPower F n).π := by
  constructor
  · intro h
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hw : Circle.exp (2 * Real.pi / n) ^ n = 1 := by
      rw [hom_pci_exp_pow, mul_div_cancel₀ _ hn0, Circle.exp_two_pi]
    have h1 : Circle.exp (2 * Real.pi / n) = 1 :=
      h (Prod.ext (hw.trans (one_pow n).symm) rfl)
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp h1
    have hpi := Real.pi_pos
    have h2 : (1 : ℝ) = m * n := by
      field_simp at hm
      nlinarith [hm]
    have h3 : (n : ℤ) ∣ 1 := ⟨m, by rw [mul_comm]; exact_mod_cast h2⟩
    have h4 := Int.le_of_dvd one_pos h3
    omega
  · intro h
    obtain ⟨c, hc⟩ := exists_ne (1 : F)
    obtain ⟨z, hz⟩ := h (1, c)
    exact hc (congrArg Prod.snd hz).symm

attribute [local instance] hom_pci_discrete_group

variable [TopologicalSpace F] [DiscreteTopology F] [BorelSpace F]

/-- The quotient of the cover by its rational subgroup. -/
noncomputable def homPciCircleTop :
    HomPciChart Circle (Quotient (QuotientGroup.rightRel (⊥ : Subgroup Circle))) ⊥ :=
  homPciQuotient ⊥ (by rw [Subgroup.coe_bot]; exact isClosed_singleton)

variable [Finite F]

omit [Group F] [MeasurableSpace F] [MeasurableSpace Circle] [BorelSpace Circle]
  [BorelSpace F] in
theorem hom_pci_circle_polish : PolishSpace (Circle × F) := by
  haveI : PolishSpace Circle := inferInstance
  haveI : PolishSpace F := inferInstance
  haveI : TopologicalSpace.IsCompletelyMetrizableSpace (Circle × F) :=
    TopologicalSpace.IsCompletelyMetrizableSpace.prod
  haveI : SecondCountableTopology (Circle × F) := inferInstance
  exact { }

/-- The actual quotient of `Circle × F` by `{±1} × 1`. -/
noncomputable def homPciCircleBase :
    HomPciChart (Circle × F) (Quotient (QuotientGroup.rightRel (homPciSign F))) (homPciSign F) :=
  haveI : PolishSpace (Circle × F) := hom_pci_circle_polish F
  homPciQuotient _ (hom_pci_sign_closed F)

theorem hom_pci_circle_normalized : HomPciNormalized homPciCircleTop (homPciCircleBase F)
    (homPciCompact homPciCircleTop) (homPciCompact (homPciCircleBase F)) :=
  hom_pci_compact_normalized _ _

/-- The measure identity for the power cover: `F` components of equal weight.  Here the image of
the cover is a proper subgroup, its kernel has `n` elements, and the point `-1` of the rational
subgroup does not lift to the (trivial) rational subgroup of the cover. -/
theorem hom_pci_circle_full_eq [Fintype F] {n : ℕ} (hn : 0 < n) :
    homPciCompact (homPciCircleBase F) = ∑ c : F, ((Fintype.card F : ℝ≥0)⁻¹) •
      (homPciCompact homPciCircleTop).map
        (homPciMap (homPciPower F n) homPciCircleTop (homPciCircleBase F) (1, c)) :=
  hom_pci_full_eq _ _ _ (hom_pci_circle_normalized F) (hom_pci_circle_reps F hn)

/-- Counter-check: a cover measure of mass `n` (the order of the kernel) violates the identity as
soon as `n ≠ 1`. -/
theorem hom_pci_circle_kernel_mass [Fintype F] {n : ℕ} (hn : 0 < n) :
    homPciCompact (homPciCircleBase F) = ∑ c : F, ((Fintype.card F : ℝ≥0)⁻¹) •
      ((n : ℝ≥0) • homPciCompact homPciCircleTop).map
        (homPciMap (homPciPower F n) homPciCircleTop (homPciCircleBase F) (1, c)) ↔ n = 1 :=
  (hom_pci_mass _ _ _ (hom_pci_circle_normalized F) (hom_pci_circle_reps F hn) n).2.trans
    Nat.cast_eq_one

/-- The component coordinate on the quotient. -/
def homPciCircleComponent (x : Quotient (QuotientGroup.rightRel (homPciSign F))) : F :=
  Quotient.lift (fun b : Circle × F => b.2) (fun _ _ h =>
    (mul_inv_eq_one.mp ((hom_pci_sign_mem F _).mp (QuotientGroup.rightRel_apply.mp h)).2).symm) x

/-- Counter-check: one component measure is not the full measure if `F` is nontrivial. -/
theorem hom_pci_circle_one_component [Nontrivial F] {n : ℕ} (hn : 0 < n) (c : F) :
    (homPciCompact homPciCircleTop).map
      (homPciMap (homPciPower F n) homPciCircleTop (homPciCircleBase F) (1, c)) ≠
        homPciCompact (homPciCircleBase F) := by
  classical
  haveI := Fintype.ofFinite F
  intro h
  obtain ⟨d, hd⟩ := exists_ne c
  set E : Set (Quotient (QuotientGroup.rightRel (homPciSign F))) :=
    homPciCircleComponent F ⁻¹' {d}
  have hE : MeasurableSet E :=
    (homPciCircleBase F).descend _ (measurable_snd (measurableSet_singleton d))
  have hval : ∀ e : F, ∀ t, homPciCircleComponent F
      (homPciMap (homPciPower F n) homPciCircleTop (homPciCircleBase F) (1, e) t) = e := by
    intro e t
    obtain ⟨z, rfl⟩ := homPciCircleTop.surj t
    rw [hom_pci_map_q]
    exact one_mul e
  have h0 : homPciCompact (homPciCircleBase F) E = 0 := by
    rw [← h, map_apply (hom_pci_map_measurable _ _ _ _) hE]
    convert measure_empty (μ := homPciCompact homPciCircleTop)
    exact eq_empty_of_forall_not_mem fun t ht => hd ((hval c t).symm.trans ht).symm
  rw [hom_pci_circle_full_eq F hn, Measure.finset_sum_apply, Finset.sum_eq_zero_iff] at h0
  have h1 := h0 d (Finset.mem_univ d)
  have hu : homPciMap (homPciPower F n) homPciCircleTop (homPciCircleBase F) (1, d) ⁻¹' E =
      univ := eq_univ_of_forall fun t => hval d t
  haveI := (hom_pci_circle_normalized F).prob_cover
  rw [Measure.smul_apply, map_apply (hom_pci_map_measurable _ _ _ _) hE, hu, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one, ENNReal.coe_eq_zero, inv_eq_zero] at h1
  exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp h1)

end CircleExample

section CircleLimit

attribute [local instance] hom_pci_discrete_group

variable [MeasurableSpace Circle] [BorelSpace Circle]

/-- A nontrivial even power has mean zero on the circle. -/
theorem hom_pci_circle_mean {n : ℕ} (hn : 0 < n) (v : ℂ) :
    ∫ z : Circle, (((z : ℂ) ^ n * v) ^ 2).re
      ∂(haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)) = 0 := by
  obtain ⟨w, hw⟩ := hom_pci_circle_root (by omega : 0 < n * 2) (Circle.exp Real.pi)
  have hw' : (w : ℂ) ^ (n * 2) = -1 := by
    have h := congrArg (fun z : Circle => (z : ℂ)) hw
    simpa [Circle.coe_exp, Complex.exp_pi_mul_I] using h
  have h := integral_mul_left_eq_self
    (μ := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle))
    (fun z : Circle => (((z : ℂ) ^ n * v) ^ 2).re) w
  have hneg : ∀ z : Circle, ((((w * z : Circle) : ℂ) ^ n * v) ^ 2).re =
      -(((z : ℂ) ^ n * v) ^ 2).re := fun z => by
    have e : (((w * z : Circle) : ℂ) ^ n * v) ^ 2 =
        (w : ℂ) ^ (n * 2) * ((z : ℂ) ^ n * v) ^ 2 := by
      rw [Circle.coe_mul]; ring
    rw [e, hw', neg_one_mul, Complex.neg_re]
  simp only [hneg, integral_neg] at h
  linarith

variable (F : ℕ → Type) [∀ i, Group (F i)] [∀ i, Fintype (F i)] [∀ i, TopologicalSpace (F i)]
  [∀ i, DiscreteTopology (F i)] [∀ i, MeasurableSpace (F i)] [∀ i, BorelSpace (F i)]

/-- A test on the quotient that sees both the circle and the component. -/
noncomputable def homPciCircleTest (u : ∀ i, F i → ℝ) (i : ℕ)
    (x : Quotient (QuotientGroup.rightRel (homPciSign (F i)))) : ℝ :=
  Quotient.lift (fun b : Circle × F i => ((b.1 : ℂ) ^ 2).re + u i b.2 / (i + 1)) (fun a b h => by
    have h' := (hom_pci_sign_mem (F i) _).mp (QuotientGroup.rightRel_apply.mp h)
    have h1 : b.1 ^ 2 = a.1 ^ 2 := by
      have := h'.1
      rw [Prod.fst_mul, Prod.fst_inv, mul_pow, inv_pow] at this
      exact mul_inv_eq_one.mp this
    have h2 : b.2 = a.2 := mul_inv_eq_one.mp h'.2
    have h3 : (b.1 : ℂ) ^ 2 = (a.1 : ℂ) ^ 2 := by
      rw [← hom_pci_circle_coe_pow, ← hom_pci_circle_coe_pow, h1]
    simp only [h2, h3]) x

/-- The sequential theorem for the circle covers.  The degree `n i`, the component group `F i` and
its order may vary and grow. The limits for the cover are proved, for every choice of components,
and `hom_cover_period_tendsto_of_sequential` gives the limit of the full integrals. -/
theorem hom_pci_circle_tendsto {n : ℕ → ℕ} (hn : ∀ i, 0 < n i) (u : ∀ i, F i → ℝ)
    (hu : ∀ i c, |u i c| ≤ 1) :
    Tendsto (fun i => ∫ x, homPciCircleTest F u i x ∂homPciCompact (homPciCircleBase (F i)))
      atTop (𝓝 0) := by
  have hm : ∀ i, Measurable (homPciCircleTest F u i) := fun i => by
    refine hom_pci_descend (homPciCircleBase (F i)) ?_
    change Measurable fun b : Circle × F i => ((b.1 : ℂ) ^ 2).re + u i b.2 / (i + 1)
    have h1 : Continuous fun b : Circle × F i => ((b.1 : ℂ) ^ 2).re :=
      Complex.continuous_re.comp ((hom_pci_circle_coe.comp continuous_fst).pow 2)
    have h2 : Continuous fun b : Circle × F i => u i b.2 / (i + 1) :=
      (continuous_of_discreteTopology.comp continuous_snd).div_const _
    exact (h1.add h2).measurable
  have hre : ∀ z : Circle, |((z : ℂ) ^ 2).re| ≤ 1 := fun z =>
    (Complex.abs_re_le_norm _).trans (by rw [norm_pow, Circle.norm_coe, one_pow])
  have hdiv : ∀ i c, |u i c / (i + 1)| ≤ 1 / ((i : ℝ) + 1) := fun i c => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < i + 1)]
    gcongr
    exact hu i c
  refine hom_pci_tendsto_finite (fun i => homPciPower (F i) (n i)) (fun _ => homPciCircleTop)
    (fun i => homPciCircleBase (F i)) (fun i => hom_pci_circle_normalized (F i))
    (fun i => hom_pci_circle_reps (F i) (hn i)) hm (fun i => ?_) fun σ => ?_
  · haveI := (hom_pci_circle_normalized (F i)).prob_full
    refine hom_pci_integrable (M := 2) (hm i) fun x => ?_
    obtain ⟨b, rfl⟩ := (homPciCircleBase (F i)).surj x
    change |((b.1 : ℂ) ^ 2).re + u i b.2 / (i + 1)| ≤ 2
    have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    linarith [abs_add ((b.1 : ℂ) ^ 2).re (u i b.2 / (i + 1)), hre b.1, hdiv i b.2]
  · have hint : ∀ i, ∫ t, homPciCircleTest F u i (homPciMap (homPciPower (F i) (n i))
        homPciCircleTop (homPciCircleBase (F i)) (1, σ i) t) ∂homPciCompact homPciCircleTop =
        u i (σ i) / (i + 1) := by
      intro i
      haveI hp : IsProbabilityMeasure
          (haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Circle)) :=
        ⟨haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle))⟩
      have hG : Measurable fun t => homPciCircleTest F u i (homPciMap (homPciPower (F i) (n i))
          homPciCircleTop (homPciCircleBase (F i)) (1, σ i) t) :=
        (hm i).comp (hom_pci_map_measurable _ _ _ _)
      refine (integral_map homPciCircleTop.measurable_q.aemeasurable
        hG.aestronglyMeasurable).trans ?_
      have hpt : ∀ z : Circle, homPciCircleTest F u i (homPciMap (homPciPower (F i) (n i))
          homPciCircleTop (homPciCircleBase (F i)) (1, σ i) (homPciCircleTop.q z)) =
          (((z : ℂ) ^ n i * 1) ^ 2).re + u i (σ i) / (i + 1) := fun z => by
        rw [hom_pci_map_q]
        change ((((z ^ n i * 1 : Circle) : ℂ)) ^ 2).re + u i (1 * σ i) / (i + 1) = _
        rw [Circle.coe_mul, hom_pci_circle_coe_pow, Circle.coe_one, one_mul]
      simp only [hpt]
      have hc : Continuous fun z : Circle => (((z : ℂ) ^ n i * 1) ^ 2).re :=
        Complex.continuous_re.comp (((hom_pci_circle_coe.pow _).mul continuous_const).pow 2)
      rw [integral_add (hc.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _), hom_pci_circle_mean (hn i)]
      simp
    simp only [hint]
    exact squeeze_zero_norm (fun i => hdiv i (σ i)) tendsto_one_div_add_atTop_nhds_zero_nat

end CircleLimit

/-! ## Example: a finite group with a rational subgroup that is not normal -/

section FiniteExample

attribute [local instance] hom_pci_discrete_group

/-- The quotient chart of a finite group. -/
def homPciFinite {B : Type*} [Group B] [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (Γ : Subgroup B) : HomPciChart B (Quotient (QuotientGroup.rightRel Γ)) Γ :=
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : BorelSpace B := inferInstance
  homPciQuotient Γ (isClosed_discrete _)

theorem hom_pci_haar_finite (B : Type*) [Group B] [Finite B] [MeasurableSpace B]
    [MeasurableSingletonClass B] : HomPciHaar B := by
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : BorelSpace B := inferInstance
  exact hom_pci_haar B

open Equiv

/-- The cover `A₃ × {±1} → S₃ × {±1}`, `(a, e) ↦ (a, 1)`, with the rational subgroup generated by
one transposition. -/
def homPciPerm [MeasurableSpace (alternatingGroup (Fin 3) × ℤˣ)]
    [MeasurableSingletonClass (alternatingGroup (Fin 3) × ℤˣ)]
    [MeasurableSpace (Perm (Fin 3) × ℤˣ)] :
    HomPciCover (⊥ : Subgroup (alternatingGroup (Fin 3) × ℤˣ))
      ((Subgroup.zpowers (swap (0 : Fin 3) 1)).prod (⊥ : Subgroup ℤˣ)) where
  π := (alternatingGroup (Fin 3)).subtype.prodMap 1
  measurable_π := measurable_of_finite _
  rational γ hγ := by rw [Subgroup.mem_bot.mp hγ, map_one]; exact one_mem _
  normal := ⟨by
    rintro _ ⟨⟨a, e⟩, rfl⟩ ⟨w, c⟩
    exact ⟨(⟨w * a * w⁻¹, (inferInstance : (alternatingGroup (Fin 3)).Normal).conj_mem a a.2 w⟩,
      1), by ext <;> simp⟩⟩

/-- The rational subgroup of this example is not normal. -/
theorem hom_pci_perm_not_normal :
    ¬ ((Subgroup.zpowers (swap (0 : Fin 3) 1)).prod (⊥ : Subgroup ℤˣ)).Normal := by
  intro h
  have h1 := h.conj_mem (swap 0 1, 1)
    (Subgroup.mem_prod.mpr ⟨Subgroup.mem_zpowers _, one_mem _⟩) (swap 1 2, 1)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (Subgroup.mem_prod.mp h1).1
  have h2 := congrArg (fun p : Perm (Fin 3) => p 2) hk
  have h3 : ((swap (0 : Fin 3) 1) ^ k) 2 = 2 :=
    Perm.zpow_apply_eq_self_of_apply_eq_self (by decide) k
  dsimp only at h2
  rw [h3] at h2
  revert h2
  decide

variable [MeasurableSpace (alternatingGroup (Fin 3) × ℤˣ)]
  [MeasurableSingletonClass (alternatingGroup (Fin 3) × ℤˣ)] [MeasurableSpace (Perm (Fin 3) × ℤˣ)]
  [MeasurableSingletonClass (Perm (Fin 3) × ℤˣ)]

omit [MeasurableSingletonClass (Perm (Fin 3) × ℤˣ)] in
theorem hom_pci_perm_reps : HomPciReps
    ((Subgroup.zpowers (swap (0 : Fin 3) 1)).prod (⊥ : Subgroup ℤˣ) ⊔ homPciPerm.π.range)
    fun c : ℤˣ => ((1 : Perm (Fin 3)), c) := by
  have hmem : ∀ b : Perm (Fin 3) × ℤˣ,
      b ∈ (Subgroup.zpowers (swap (0 : Fin 3) 1)).prod (⊥ : Subgroup ℤˣ) ⊔ homPciPerm.π.range ↔
        b.2 = 1 := by
    intro b
    constructor
    · intro h
      have hle : (Subgroup.zpowers (swap (0 : Fin 3) 1)).prod (⊥ : Subgroup ℤˣ) ⊔
          homPciPerm.π.range ≤ (MonoidHom.snd (Perm (Fin 3)) ℤˣ).ker := by
        refine sup_le (fun b hb => (Subgroup.mem_prod.mp hb).2) ?_
        rintro _ ⟨z, rfl⟩
        rfl
      exact hle h
    · rintro h
      obtain ⟨p, e⟩ := b
      obtain rfl : e = 1 := h
      have hs : ((swap (0 : Fin 3) 1, 1) : Perm (Fin 3) × ℤˣ) ∈
          (Subgroup.zpowers (swap (0 : Fin 3) 1)).prod (⊥ : Subgroup ℤˣ) :=
        Subgroup.mem_prod.mpr ⟨Subgroup.mem_zpowers _, one_mem _⟩
      rcases Int.units_eq_one_or (Perm.sign p) with hp | hp
      · exact Subgroup.mem_sup_right ⟨(⟨p, Perm.mem_alternatingGroup.mpr hp⟩, 1), rfl⟩
      · have hq : Perm.sign (swap (0 : Fin 3) 1 * p) = 1 := by
          rw [Perm.sign_mul, hp, Perm.sign_swap (by decide)]; rfl
        have h2 := Subgroup.mem_sup_right (S := (Subgroup.zpowers (swap (0 : Fin 3) 1)).prod
          (⊥ : Subgroup ℤˣ)) (show ((swap (0 : Fin 3) 1 * p, 1) : Perm (Fin 3) × ℤˣ) ∈
            homPciPerm.π.range from ⟨(⟨_, Perm.mem_alternatingGroup.mpr hq⟩, 1), rfl⟩)
        have h3 := mul_mem (Subgroup.mem_sup_left hs) h2
        simpa [← mul_assoc] using h3
  intro b
  exact ⟨b.2, (hmem _).mpr (mul_inv_cancel b.2), fun c hc =>
    (mul_inv_eq_one.mp ((hmem _).mp hc)).symm⟩

omit [MeasurableSingletonClass (Perm (Fin 3) × ℤˣ)] in
/-- The multiplicity is two: it is the order of the kernel. -/
theorem hom_pci_perm_degree : homPciDegree homPciPerm = 2 := by
  have h := hom_pci_index homPciPerm
  have hΓ := Subgroup.card_mul_index
    ((Subgroup.zpowers (swap (0 : Fin 3) 1)).prod (⊥ : Subgroup ℤˣ))
  have h1 : Nat.card ((Subgroup.zpowers (swap (0 : Fin 3) 1)).prod (⊥ : Subgroup ℤˣ)) = 2 := by
    rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_zpowers,
      Subgroup.card_bot, mul_one]
    exact orderOf_eq_prime (by ext x; simp [sq]) (by decide)
  have h2 : Nat.card (Perm (Fin 3) × ℤˣ) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h3 : Nat.card (alternatingGroup (Fin 3) × ℤˣ) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [← hom_pci_reps_card hom_pci_perm_reps, Subgroup.index_bot, h3, Nat.card_eq_fintype_card,
    Fintype.card_units_int] at h
  rw [h1, h2] at hΓ
  have h4 : ((Subgroup.zpowers (swap (0 : Fin 3) 1)).prod (⊥ : Subgroup ℤˣ)).index = 6 := by omega
  rw [h4] at h
  omega

/-- Counting measures: the two components together cover every point of `Γ\B` twice. -/
theorem hom_pci_perm_count :
    ∑ c : ℤˣ, (count : Measure (Quotient (QuotientGroup.rightRel
      (⊥ : Subgroup (alternatingGroup (Fin 3) × ℤˣ))))).map
        (homPciMap homPciPerm (homPciFinite _) (homPciFinite _) (1, c)) = 2 • count := by
  have h := hom_pci_count homPciPerm (homPciFinite _) (homPciFinite _) (hom_pci_haar_finite _)
    (hom_pci_haar_finite _) hom_pci_perm_reps
  rwa [hom_pci_perm_degree] at h

end FiniteExample

end Manin
