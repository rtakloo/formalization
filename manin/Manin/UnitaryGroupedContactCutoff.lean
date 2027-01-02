import Manin.UnitaryWholeBlockWedgePoleApplication
import Manin.UnitaryJointDiscard
import Manin.UnitaryResidueRefinement
import Manin.UnitaryContactHeckeGrouping

/-! Provisional A182. arXiv:2612.37749v1, §§30–32, lines 7050–7140, 7380–7394,
7447–7466, 7470–7529 and 7548–7567. The same unrestricted sample supplies
both exceptional masses. The recorded insertion is fixed on the larger event.
The whole-block estimate follows from the wedge-pole histories at each outside record. -/

namespace Manin

open Finset Filter Real MeasureTheory
open scoped Classical

section Selector

variable {Ω R J : Type}

/-- A record occurs on the original event for at least one individual contact. -/
def unitaryGroupedKeep (record : Ω → R) (F₀ : Ω → J → Prop) (r : R) : Prop :=
  ∃ ω z, record ω = r ∧ F₀ ω z

/-- Choose a single tuple per occurring record, independently of the further restriction. -/
noncomputable def unitaryGroupedRepresentative [Nonempty Ω]
    (record : Ω → R) (F₀ : Ω → J → Prop) (r : R) : Ω :=
  if h : unitaryGroupedKeep record F₀ r then Classical.choose h else Classical.ofNonempty

theorem unitary_grouped_representative [Nonempty Ω] (record : Ω → R) (F₀ : Ω → J → Prop)
    {r : R} (hr : unitaryGroupedKeep record F₀ r) :
    let ω := unitaryGroupedRepresentative record F₀ r
    ∃ z, record ω = r ∧ F₀ ω z := by
  simp only [unitaryGroupedRepresentative, dif_pos hr]
  exact Classical.choose_spec hr

end Selector

section Prime

variable {Ω R J X U V K H G L A : Type} [Group U] [Group V] [Group K] [Group H] [Group G]
  [Group L] [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace K] [TopologicalSpace U]

/-- Split action and insertion data at one prime. The geometric point and insertion
are supplied on tuples. The cutoff chooses the representative used by both. -/
structure UnitaryGroupedContactPrime (Ω J X U V K H G L A : Type)
    [Group U] [Group V] [Group K] [Group H] [Group G] [Group L]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace K] [TopologicalSpace U]
    (q : ℕ) where
  cover : G →* H
  localData : A → UnitaryHeckeSplitLocal U V K H G cover q
  red : K →* L
  Hplus : Subgroup L
  D : A → Type
  [finiteOrbit : ∀ a, Fintype (D a)]
  [action : ∀ a, MulAction L (D a)]
  base : ∀ a, D a
  fixBase : ∀ a v, red ((localData a).t v) • base a = base a
  covered : ∀ a u, red ((localData a).π u) ∈ Hplus
  orbit : ∀ a, Function.Surjective (fun k ↦ red k • base a)
  measurableFiber : ∀ a d, MeasurableSet {k | red k • base a = d}
  classOf : J → A
  contact : ∀ z, D (classOf z)
  x : Ω → X
  insert : Ω → ∀ a, D a → X
  point : Ω → A → K → X
  op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)
  μ : Measure K

attribute [instance] UnitaryGroupedContactPrime.finiteOrbit UnitaryGroupedContactPrime.action

variable {q : ℕ} (g : UnitaryGroupedContactPrime Ω J X U V K H G L A q)

/-- On every tuple that can represent a kept record, the reduced and Haar
insertions agree with the geometric insertion and the given operator. -/
def UnitaryGroupedContactPrime.Insertion (F₀ : Ω → J → Prop) (φplus : X → ℝ) : Prop :=
  ∀ ω z, F₀ ω z →
    (∀ a k, g.point ω a k = g.insert ω a (g.red k • g.base a)) ∧
    ∀ a, g.op a φplus (g.x ω) = ∫ k, φplus (g.point ω a k) ∂g.μ

/-- Each contact retains its own weight and orbit, including within a common class. -/
noncomputable def UnitaryGroupedContactPrime.test [Nonempty Ω] (record : Ω → R)
    (F₀ : Ω → J → Prop) (φplus : X → ℝ) (r : R) (z : J) (d : g.D (g.classOf z)) : ℝ :=
  if unitaryGroupedKeep record F₀ r then
    φplus (g.insert (unitaryGroupedRepresentative record F₀ r) (g.classOf z) d)
  else 0

variable [Fintype A] [DecidableEq A] [Fintype J] [Nonempty Ω]

/-- Grouped Hecke value on a kept frame, extended by zero. -/
noncomputable def UnitaryGroupedContactPrime.value (record : Ω → R) (F₀ : Ω → J → Prop)
    (ξ : J → ℝ) (φplus : X → ℝ) (r : R) : ℝ :=
  if unitaryGroupedKeep record F₀ r then
    unitaryContactHeckeMixture g.classOf ξ g.op φplus
      (g.x (unitaryGroupedRepresentative record F₀ r))
  else 0

/-- The uniform finite mean in A141 follows from the original contact weights. -/
theorem unitary_grouped_contact_mean [MeasurableMul K] [IsProbabilityMeasure g.μ]
    [g.μ.IsMulLeftInvariant] (record : Ω → R) (F₀ : Ω → J → Prop)
    (ξ : J → ℝ) (hξ : ∀ z, 0 ≤ ξ z) (hξSum : ∑ z, ξ z = 1)
    (φplus : X → ℝ) (hinsert : g.Insertion F₀ φplus) (B : ℝ) (hB : 0 ≤ B)
    (hval : ∀ r, g.value record F₀ ξ φplus r ≤ B) :
    ∀ r, ∑ z, ξ z * ((∑ d, g.test record F₀ φplus r z d) /
      Fintype.card (g.D (g.classOf z))) ≤ B := by
  let rep := unitaryGroupedRepresentative record F₀
  refine unitary_hecke_grouped_record_mean (μK := g.μ) g.localData g.red g.Hplus g.D
    g.base g.fixBase g.covered g.orbit g.measurableFiber g.classOf ξ hξ hξSum
    (unitaryGroupedKeep record F₀) (fun r ↦ g.x (rep r)) (fun r ↦ g.insert (rep r))
    (fun r ↦ g.point (rep r)) ?_ φplus g.op ?_ B hB ?_
  · intro r hr
    obtain ⟨z, _, hz⟩ := unitary_grouped_representative record F₀ hr
    exact (hinsert _ z hz).1
  · intro r hr
    obtain ⟨z, _, hz⟩ := unitary_grouped_representative record F₀ hr
    exact (hinsert _ z hz).2
  · intro r hr
    simpa only [UnitaryGroupedContactPrime.value, if_pos hr, rep] using hval r

end Prime

section Joint

variable {I Ω X : Type} {R J U V K H G L A : I → Type}
    [Fintype I] [∀ i, Fintype (R i)] [∀ i, Fintype (J i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Group (U i)] [∀ i, Group (V i)] [∀ i, Group (K i)] [∀ i, Group (H i)]
    [∀ i, Group (G i)] [∀ i, Group (L i)] [∀ i, MeasurableSpace (U i)]
    [∀ i, MeasurableSpace (V i)] [∀ i, MeasurableSpace (K i)] [∀ i, TopologicalSpace (U i)]
    {q : I → ℕ} (g : ∀ i, UnitaryGroupedContactPrime Ω (J i) X (U i) (V i) (K i)
      (H i) (G i) (L i) (A i) (q i))

/-- The supremum is zero when no record occurs on the larger restriction. -/
noncomputable def unitaryGroupedHeckeSup [Nonempty Ω] (record : ∀ i, Ω → R i)
    (F₀ : ∀ i, Ω → J i → Prop) (ξ : ∀ i, J i → ℝ) (φplus : X → ℝ) : ℝ :=
  sSup (insert 0 (Set.range fun s : Σ i, R i ↦
    (g s.1).value (record s.1) (F₀ s.1) (ξ s.1) φplus s.2))

theorem unitary_grouped_hecke_sup [Nonempty Ω] (record : ∀ i, Ω → R i)
    (F₀ : ∀ i, Ω → J i → Prop) (ξ : ∀ i, J i → ℝ) (φplus : X → ℝ) :
    0 ≤ unitaryGroupedHeckeSup g record F₀ ξ φplus ∧
      ∀ i r, (g i).value (record i) (F₀ i) (ξ i) φplus r ≤
        unitaryGroupedHeckeSup g record F₀ ξ φplus := by
  let f := fun s : Σ i, R i ↦ (g s.1).value (record s.1) (F₀ s.1) (ξ s.1) φplus s.2
  have hb := ((Set.finite_range f).insert (0 : ℝ)).bddAbove
  exact ⟨le_csSup hb (Or.inl rfl), fun i r ↦
    le_csSup hb (Or.inr ⟨⟨i, r⟩, rfl⟩)⟩

end Joint

/-- The denominator in the cutoff corollary is positive and no larger than
the denominator of the per-cut entropy estimate. -/
theorem unitary_grouped_cutoff_denominator {t : ℝ} (ht : 0 < t) :
    0 < t - 1 + exp (-t) ∧ t - 1 + exp (-t) ≤ t * min t 1 := by
  refine ⟨by linarith [one_sub_lt_exp_neg ht.ne'], ?_⟩
  rcases le_total t 1 with h | h
  · rw [min_eq_left h, exp_neg]
    have h₁ : 0 < t + 1 := by positivity
    calc
      _ ≤ t - 1 + (t + 1)⁻¹ :=
        add_le_add_left (inv_anti₀ h₁ (add_one_le_exp t)) _
      _ = t ^ 2 / (t + 1) := by field_simp; ring
      _ ≤ t * t := by
        rw [← sq]
        exact div_le_self (sq_nonneg _) (by linarith)
  · rw [min_eq_right h, mul_one]
    linarith [exp_le_exp.mpr (neg_nonpos.mpr ht.le), exp_zero]

section Block

open Module

/-- The original conditional block law, prefix indexing and section data.
The escape estimate will be derived from the histories at each outside record. -/
structure UnitaryGroupedDiscardInputs (Ω A : Type) [Fintype A] (w : Ω → ℝ) (T : Finset ℕ)
    (a d C L Q C₁ R₁ : ℝ) (n : ℕ) where
  O : Type
  W : Type
  X : Type
  [group : Group X]
  ι : Type
  G : Type
  R : Type
  [finiteOutside : Fintype O]
  [finiteBlock : Fintype W]
  [finiteCoeff : Fintype ι]
  [addGroup : AddCommGroup G]
  [finiteEval : Fintype G]
  [zeroValue : Zero R]
  split : Ω ≃ O × W
  outside : O → ℝ
  block : O → W → ℝ
  outside_nonneg : ∀ o, 0 ≤ outside o
  outside_total : ∑ o, outside o = 1
  block_nonneg : ∀ o u, 0 ≤ block o u
  block_total : ∀ o, ∑ u, block o u = 1
  weight : ∀ ω, w ω = outside (split ω).1 * block (split ω).1 (split ω).2
  prefixIndex : Ω → A
  frame : Ω → X
  regular : O → W → Prop
  frames : O → W → Set X
  hits : O → A → X → Finset ℕ
  eval : O → A → (ι → ℤ) →+ G
  value : O → A → (ι → ℤ) → X → R
  norm : R → ℤ
  sectionOf : O → A → (ι → ℤ) → X → Prop
  proper : (X → Prop) → Prop
  degree : (X → Prop) → ℕ
  budget : O → ℝ
  size : O → ℕ
  box : ∀ o, a * Q ^ (n + 1) / L ^ (2 * n + 1) ≤
    log ((size o + 1 : ℕ) : ℝ) * Fintype.card ι
  list : log (Fintype.card G : ℝ) ≤ d * Q ^ (n + 1) / L ^ (2 * n + 4)
  zero_norm : ∀ y, norm y = 0 → y = 0
  section_mem : ∀ o r z x, value o r z x = 0 → sectionOf o r z x
  subset : ∀ o u, regular o u → ∀ x ∈ frames o u, ∀ r, hits o r x ⊆ T
  family : ∀ o (z : A → ι → ℤ),
    (∀ r, z r ≠ 0 ∧ (∀ i, |z r i| ≤ (size o : ℤ)) ∧ eval o r (z r) = 0) →
      (∀ r, proper (sectionOf o r (z r))) ∧
      (∑ r, (degree (sectionOf o r (z r)) : ℝ)) ≤ budget o
  geometry : ∀ o r z, z ≠ 0 → (∀ i, |z i| ≤ (size o : ℤ)) → eval o r z = 0 →
    ∀ u, regular o u → ∀ x ∈ frames o u,
      (∀ p ∈ hits o r x, (p : ℤ) ∣ norm (value o r z x)) ∧
      (norm (value o r z x) ≠ 0 → log |(norm (value o r z x) : ℝ)| ≤ C * (Q / L))

attribute [instance] UnitaryGroupedDiscardInputs.group

variable {Ω A : Type} [Fintype A] {w : Ω → ℝ} {S : Finset ℕ}
    {a d C L Q C₁ R₁ : ℝ} {n : ℕ}
    (D : UnitaryGroupedDiscardInputs Ω A w S a d C L Q C₁ R₁ n)

/-- The layer data at one outside record. The initial law and relative frames
are identified with the original block. One clearing integer is fixed before
the choice of history, layer and component. -/
structure UnitaryGroupedBlockGeometry (o : D.O) where
  I : Type
  P : Type
  Z : Type
  H : Type
  F : Type
  M : Type
  ι : Type
  R : Type
  T : Type
  η : Type
  E : I → Type
  [groupH : Group H]
  [finiteH : Fintype H]
  [fieldF : Field F]
  [numberFieldF : NumberField F]
  [addGroupM : AddCommGroup M]
  [moduleM : Module F M]
  [finiteM : FiniteDimensional F M]
  [nontrivialM : Nontrivial M]
  [finiteι : Fintype ι]
  [orderι : LinearOrder ι]
  [ringR : CommRing R]
  [domainR : IsDomain R]
  [valuationR : IsDiscreteValuationRing R]
  [groupT : Group T]
  [finiteT : Finite T]
  [finiteη : Fintype η]
  [decidableη : DecidableEq η]
  [fieldE : ∀ i, Field (E i)]
  [numberFieldE : ∀ i, NumberField (E i)]
  K : Subgroup D.X
  data : UnitaryWholeBlockData D.W I (ℕ × P) D.X
  irreducible : Set D.X → Prop
  dim : Set D.X → ℕ
  red : K →* H
  Ad : D.X →* (End F M)ˣ
  e : Basis ι F (End F M)
  A' : ℕ
  D' : ℕ
  B' : ℝ
  C' : ℝ
  K' : ℝ
  φ : ∀ i, F →+* E i
  D₀ : ℕ
  N : ℕ
  position : I → ℕ
  X : ℕ → ℕ → ℝ
  d₀ : ℕ
  c : ℝ
  sep : ℝ
  hrecords : (data.tail 0).records = @univ D.W D.finiteBlock
  hweight : (data.tail 0).weight = D.block o
  hregular : data.regular 0 (fun _ _ ↦ none) = D.regular o
  hframes : (fun u ↦ data.relative data.base '' data.frames 0 (fun _ _ ↦ none) u) =
    D.frames o
  hconstant : (data.layers : ℝ) * ((N : ℝ) *
    ((Fintype.card H : ℝ) * (C' / log 2 + 2 * K'))) = C₁
  hscale₀ : data.scale 0 = R₁
  hd₀ : 0 < d₀
  hexp : c * (finrank ℚ F : ℝ) < sep
  hone : ∀ x, data.relative x 1 = x
  hmul : ∀ x a c, data.relative (data.relative x a) c = data.relative x (a * c)
  hB : 1 ≤ B'
  hC : 0 ≤ C'
  hK : 0 ≤ K'
  hsep : 4 * (((D₀ + D' : ℕ) : ℝ) + 1) ≤ 3 * sep
  hscale : ∀ l < data.layers, 2 ≤ data.scale l ∧ data.scale l ≤ data.cap l ∧
    data.cap l ^ sep ≤ data.scale (l + 1)
  hlog : ∀ l < data.layers, log B' ≤ data.scale l ^ (1 / 8 : ℝ)
  hR : 1 ≤ data.scale 0
  hbudget : D.budget o ≤ data.scale 0 ^ (1 / 4 : ℝ)
  htrace : ∀ V, irreducible V → V.Nonempty
  hdecomp : UnitaryWholeBlockDecomposition D.proper irreducible dim D.degree data.layers
  history : ∀ l past V, l + dim V < data.layers → irreducible V → V.Nonempty →
    (D.degree V : ℝ) ≤ data.scale l →
    Nonempty (UnitaryWholeBlockWedgePoleHistory (Z := Z) (R := R) (T := T) (η := η)
      data irreducible dim D.degree red Ad e A' D' B' C' K' l past V φ D₀ N position
      d₀ (X l) c sep)

attribute [instance]
  UnitaryGroupedBlockGeometry.groupH
  UnitaryGroupedBlockGeometry.finiteH
  UnitaryGroupedBlockGeometry.fieldF
  UnitaryGroupedBlockGeometry.numberFieldF
  UnitaryGroupedBlockGeometry.addGroupM
  UnitaryGroupedBlockGeometry.moduleM
  UnitaryGroupedBlockGeometry.finiteM
  UnitaryGroupedBlockGeometry.nontrivialM
  UnitaryGroupedBlockGeometry.finiteι
  UnitaryGroupedBlockGeometry.orderι
  UnitaryGroupedBlockGeometry.ringR
  UnitaryGroupedBlockGeometry.domainR
  UnitaryGroupedBlockGeometry.valuationR
  UnitaryGroupedBlockGeometry.groupT
  UnitaryGroupedBlockGeometry.finiteT
  UnitaryGroupedBlockGeometry.finiteη
  UnitaryGroupedBlockGeometry.decidableη
  UnitaryGroupedBlockGeometry.fieldE
  UnitaryGroupedBlockGeometry.numberFieldE

/-- Apply the dimension induction with the very same degree budget used for
the auxiliary sections in the discard estimate. -/
theorem unitary_grouped_whole_block (o : D.O) (g : UnitaryGroupedBlockGeometry D o) :
    UnitaryWholeBlock (@univ D.W D.finiteBlock) (D.block o) (D.regular o)
      (D.frames o) D.proper D.degree (D.budget o) C₁ R₁ := by
  have h : UnitaryWholeBlock (g.data.tail 0).records (g.data.tail 0).weight
      (g.data.regular 0 (fun _ _ ↦ none))
      (fun u ↦ g.data.relative g.data.base '' g.data.frames 0 (fun _ _ ↦ none) u)
      D.proper D.degree (D.budget o)
      (g.data.layers * (g.N * (Fintype.card g.H * (g.C' / log 2 + 2 * g.K'))))
      (g.data.scale 0) :=
    unitary_whole_block_wedge_pole_application
    (Z := g.Z) (R := g.R) (T := g.T) (η := g.η) g.data g.irreducible g.dim D.degree
    g.red g.Ad g.e g.A' g.D' g.B' g.C' g.K' g.φ g.D₀ g.N g.position D.proper g.X
    (budget := D.budget o) g.hd₀ g.hexp g.hone g.hmul g.hB g.hC g.hK g.hsep g.hscale
    g.hlog g.hR g.hbudget g.htrace g.hdecomp g.history
  rw [g.hrecords, g.hweight, g.hregular, g.hframes, g.hconstant, g.hscale₀] at h
  exact @h

private noncomputable def groupedDiscardBlock (geometry : ∀ o, UnitaryGroupedBlockGeometry D o) :
    UnitaryDiscardBlock Ω A w S a d C L Q C₁ R₁ n where
  O := D.O
  W := D.W
  X := D.X
  ι := D.ι
  G := D.G
  R := D.R
  finiteOutside := D.finiteOutside
  finiteBlock := D.finiteBlock
  finiteCoeff := D.finiteCoeff
  addGroup := D.addGroup
  finiteEval := D.finiteEval
  zeroValue := D.zeroValue
  split := D.split
  outside := D.outside
  block := D.block
  outside_nonneg := D.outside_nonneg
  outside_total := D.outside_total
  block_nonneg := D.block_nonneg
  block_total := D.block_total
  weight := D.weight
  prefixIndex := D.prefixIndex
  frame := D.frame
  regular := D.regular
  frames := D.frames
  hits := D.hits
  eval := D.eval
  value := D.value
  norm := D.norm
  sectionOf := D.sectionOf
  proper := D.proper
  degree := D.degree
  budget := D.budget
  size := D.size
  box := D.box
  list := D.list
  zero_norm := D.zero_norm
  section_mem := D.section_mem
  subset := D.subset
  family := D.family
  geometry := D.geometry
  whole := fun o ↦ unitary_grouped_whole_block D o (geometry o)

end Block

/-- Joint cutoff on the full block law. The fixed-prime comparison uses the
inverse of the entire ordered product. The block histories supply the escape
estimate for the unrestricted family of prefixes. -/
theorem unitary_grouped_contact_cutoff (n f N : ℕ) {δ δ' η a d c C : ℝ}
    (hδ : 0 < δ) (hδ' : 0 < δ') (hs : δ + δ' < 1 / 12) (hη : 0 < η)
    (ha : 0 < a) (hc : 0 < c) :
    ∃ m₀ : ℕ, ∀ᶠ L : ℝ in atTop,
      ∀ {m T : ℕ} {Q : ℝ} {S : Finset ℕ}, m₀ ≤ m → 2 ≤ Q →
        (∀ p ∈ S, p.Prime ∧ Q ≤ (p : ℝ) ∧ (p : ℝ) < 2 * Q) →
        c * L ^ (-(1 : ℝ) / 4) * (Q / log Q) ≤ (S.card : ℝ) →
        ∀ {Ω I X : Type} [Fintype Ω] [Fintype I] [Nonempty Ω]
          {R J U V K H G Z A Y : I → Type} {P W : Fin m → Type} {E D : I → Fin m → Type}
          [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] [∀ i, Fintype (J i)]
          [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
          [∀ i, Group (U i)] [∀ i, Group (V i)] [∀ i, Group (K i)] [∀ i, Group (H i)]
          [∀ i, Group (G i)] [∀ i, Group (Z i)] [∀ i, MeasurableSpace (U i)]
          [∀ i, MeasurableSpace (V i)] [∀ i, MeasurableSpace (K i)]
          [∀ i, TopologicalSpace (U i)] [∀ i, MeasurableMul (K i)]
          [∀ i, Fintype (Z i)] [∀ i, DecidableEq (Z i)]
          [∀ i, Group (Y i)] [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
          [∀ b, Fintype (W b)]
          (p : I ≃ ↥S)
          (g : ∀ i, UnitaryGroupedContactPrime Ω (J i) X (U i) (V i) (K i)
            (H i) (G i) (Z i) (A i) (p i).val)
          [∀ i, IsProbabilityMeasure (g i).μ] [∀ i, (g i).μ.IsMulLeftInvariant]
          [∀ i, (g i).Hplus.Normal]
          (reduce : ∀ i, Z i →* Y i) (w : Ω → ℝ) (v : I → ℝ) (ξ : ∀ i, J i → ℝ)
          (record : ∀ i, Ω → R i) (residue : ∀ i, Ω → Fin m → Z i)
          (project : ∀ i b, R i → P b) (y : ∀ i, R i → Z i)
          (coarse : ∀ i b, Ω → E i b) (fine : ∀ i b, Ω → D i b)
          (test : ∀ i, Fin m → Ω → Z i)
          (ρ : ∀ i, Z i → Matrix (Fin N) (Fin N) (ZMod ((p i).val ^ f)))
          (F₀ F : ∀ i, Ω → J i → Prop) (xout : ∀ i, Ω → J i → X)
          (φ φplus : X → ℝ) (C₁ R₁ : Fin m → ℝ) (K₀ C₀ eφ M : ℝ)
          (blocks : ∀ b, UnitaryGroupedDiscardInputs Ω (W b) w S a d C L Q (C₁ b) (R₁ b) n)
          (_geometry : ∀ b o, UnitaryGroupedBlockGeometry (blocks b) o)
          (encode : ∀ b, (blocks b).O → P b → W b),
          C₀ ≤ Q → 0 ≤ K₀ → 0 < T → 0 ≤ eφ → 0 ≤ M →
          (∀ i, (Fintype.card (Z i) : ℝ) ≤ C₀ * ((p i).val : ℝ) ^ ((n : ℝ) * f)) →
          (∀ i, UnitaryDyadicPair n ((p i).val : ℝ) η (reduce i)) →
          (∀ i, UnitaryDyadicTriple ((p i).val : ℝ) (g i).Hplus) →
          (∀ i, Function.Injective (ρ i)) →
          (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 →
          (∀ i, 0 ≤ v i) → (∑ i, v i) = 1 → (∀ i, v i ≤ K₀ / (S.card : ℝ)) →
          (∀ i z, 0 ≤ ξ i z) → (∀ i, ∑ z, ξ i z = 1) →
          (∀ i b, UnitaryRefinementLabels (record i) (residue i) (project i) b
            (coarse i b) (fine i b) (test i b)) →
          (∀ i b, UnitaryRefinementEstimate T w (coarse i b) (fine i b) (test i b)) →
          (∀ b o, Set.InjOn (encode b o)
            {r | ∃ i ω, ((blocks b).split ω).1 = o ∧ project i b (record i ω) = r}) →
          (∀ b i ω, encode b ((blocks b).split ω).1 (project i b (record i ω)) =
            (blocks b).prefixIndex ω) →
          (∀ b i ω z, F₀ i ω z → (blocks b).regular ((blocks b).split ω).1 ((blocks b).split ω).2 ∧
            (blocks b).frame ω ∈ (blocks b).frames ((blocks b).split ω).1 ((blocks b).split ω).2) →
          (∀ b i ω, (blocks b).regular ((blocks b).split ω).1 ((blocks b).split ω).2 →
            (blocks b).frame ω ∈ (blocks b).frames ((blocks b).split ω).1 ((blocks b).split ω).2 →
            ((p i).val ∈ (blocks b).hits ((blocks b).split ω).1
              (encode b ((blocks b).split ω).1 (project i b (record i ω)))
              ((blocks b).frame ω) ↔
              reduce i (residue i ω b) ∈ unitaryResidueOmega n δ ((p i).val : ℝ) (reduce i)
                (unitaryResidueMu w (record i) (residue i) (project i) (record i ω) b))) →
          (∀ i ω z, F i ω z → F₀ i ω z) →
          (∀ x, 0 ≤ φ x ∧ φ x ≤ M) → (∀ x, 0 ≤ φplus x) →
          (∀ i, (g i).Insertion (F₀ i) φplus) →
          (∀ i ω z, F₀ i ω z → ∀ ω' z', F₀ i ω' z' → record i ω' = record i ω →
            φ (xout i ω z) ≤ φplus ((g i).insert ω' ((g i).classOf z)
              ((y i (record i ω) * unitaryContactProduct (residue i ω))⁻¹ •
                (g i).contact z)) + eφ) →
          ∀ t : ℝ, 0 < t →
            let H₀ := unitaryGroupedHeckeSup g record F₀ ξ φplus
            let discard := (m : ℝ) * Q ^ (-δ') +
              ∑ b, K₀ * (L ^ (-(1 : ℝ) / 2) + C₁ b * R₁ b ^ (-(1 : ℝ) / 2))
            let bound := fun u : ℝ ↦ exp (m * t) * (1 + 2 * Q ^ (-1 / 4 : ℝ)) * H₀ +
              eφ + M * (discard +
                (m : ℝ) * 192 * (1 + (f : ℝ) * (N : ℝ) ^ 2) * log (2 * Q) / (T * u))
            let actual := unitaryLastAverage w v ξ
              (fun i ω z ↦ if F i ω z then φ (xout i ω z) else 0)
            actual ≤ bound (t * min t 1) ∧ actual ≤ bound (t - 1 + exp (-t)) := by
  obtain ⟨m₀, hcut⟩ := unitary_contact_cutoff_removal n f hδ hδ' hs hη
  refine ⟨m₀, ?_⟩
  filter_upwards [unitary_joint_discard (d := d) (C := C) ha hc] with L hdiscard
  intro m T Q S hm hQ hS hcount Ω I X _ _ _ R J U V K H G Z A Y P W E D
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p g _ _ _ reduce w v ξ
    record residue project y coarse fine test ρ F₀ F xout φ φplus C₁ R₁ K₀ C₀ eφ M
    blocks geometry encode
    hC₀ hK₀ hT heφ hM hsize hpair htriple hρ hw hwSum hv hvSum hcap hξ hξSum hlabels hest
    hinj hprefix hframe hhit hsub hφ hplus hinsert htransfer t ht H₀ discard bound actual
  have hQ' : 1 < Q := by linarith
  have hlo (i) := (hS _ (p i).property).2.1
  have hhi (i) := (hS _ (p i).property).2.2
  let B := fun b ↦ groupedDiscardBlock (blocks b) (geometry b)
  have hD := hdiscard hQ' hS hcount p (fun i ↦ ((p i).val : ℝ))
    (fun i ↦ reduce i) w v ξ record residue project F δ δ' K₀ C₁ R₁ B encode
    hδ' hK₀ (fun _ ↦ rfl) hw hwSum hv hvSum hcap hξ hξSum hinj hprefix
    (fun b i ω z hz ↦ hframe b i ω z (hsub i ω z hz)) hhit
  have hE := unitary_residue_refinement_bound w v ξ record residue project coarse fine test
    (fun i ↦ (p i).val) ρ hρ hQ'.le hlo hhi hw hwSum hv hvSum hξ hξSum hlabels hest hT ht
  obtain ⟨hH, hval⟩ := unitary_grouped_hecke_sup g record F₀ ξ φplus
  letI htrans : ∀ i z, MulAction.IsPretransitive (g i).Hplus
      ((g i).D ((g i).classOf z)) := fun i z ↦
    unitary_hecke_contact_transitive ((g i).localData ((g i).classOf z)).π
      ((g i).localData ((g i).classOf z)).t (g i).red (g i).Hplus
      ((g i).base ((g i).classOf z)) ((g i).localData ((g i).classOf z)).factorization
      ((g i).fixBase _) ((g i).covered _) ((g i).orbit _)
  have hmain : actual ≤ bound (t * min t 1) := by
    dsimp only [actual, bound]
    rw [← mul_assoc (T : ℝ) t]
    refine hcut hm Q C₀ hQ hC₀ (P := fun _ ↦ P)
      (A := fun i z ↦ (g i).D ((g i).classOf z)) (fun i ↦ ((p i).val : ℝ))
      reduce (fun i ↦ (g i).Hplus) w v ξ record residue project y (fun i ↦ (g i).contact)
      (fun i ↦ (g i).test (record i) (F₀ i) φplus) F₀ F (fun i ω z ↦ φ (xout i ω z))
      t H₀ eφ M discard _ hlo hsize hpair htriple hw hwSum hv hvSum hξ hξSum hsub
      (fun _ _ _ ↦ hφ _) ?_ ht heφ hM ?_ ?_ hD hE
    · intro i r z u
      dsimp only [UnitaryGroupedContactPrime.test]
      split
      · exact hplus _
      · exact le_rfl
    · intro i ω z hz
      have hk : unitaryGroupedKeep (record i) (F₀ i) (record i ω) := ⟨ω, z, rfl, hz⟩
      obtain ⟨z', hr, hz'⟩ := unitary_grouped_representative (record i) (F₀ i) hk
      dsimp only [UnitaryGroupedContactPrime.test]
      rw [if_pos hk]
      exact htransfer i ω z hz _ z' hz' hr
    · exact fun i ↦ unitary_grouped_contact_mean (g i) (record i) (F₀ i) (ξ i)
        (hξ i) (hξSum i) φplus (hinsert i) H₀ hH (hval i)
  refine ⟨hmain, hmain.trans ?_⟩
  obtain ⟨hpos, hle⟩ := unitary_grouped_cutoff_denominator ht
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have hlog : 0 ≤ log (2 * Q) := log_nonneg (by linarith)
  dsimp only [bound]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hM
  apply add_le_add_left
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos hT' hpos)
    (mul_le_mul_of_nonneg_left hle hT'.le)

end Manin
