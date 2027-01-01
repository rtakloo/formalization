import Manin.UnitaryMarkCoherent
import Manin.UnitaryMarkDeletion
import Manin.UnitaryMarkFinalMesh

/-! §§19, 33–34. A single choice of places supplies the marked boxes for
all deletion rounds and the separate fixed mesh at the terminal scale. -/

namespace Manin

open NumberField Real Filter Topology Asymptotics
open scoped Classical nonZeroDivisors

variable {ι α κ σ : Type} [Fintype ι] [Fintype α] [Fintype κ] [Fintype σ]
    {B E : Type} [Field B] [NumberField B] [Field E] [NumberField E] [IsGalois ℚ E]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Algebra B (K i)]
    {S : Finset ℕ} {N : ℕ} {block : α → ℕ} {δ : ℝ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (hs : ∀ i, UnitaryRaySupport (q i) S)
    (pick : ∀ p ∈ unitarySplit E \ (S : Set ℕ), UnitaryMarking B q S p)
    (W : UnitaryMarkWindows K S α)

/-- The place at every slot is the chosen place above the same base prime. -/
def UnitaryMarkCompatible : Prop :=
  ∀ a (p : ↥(W.window a)), ∃ hp, W.place a p = (pick p.val hp).place (W.label a)

/-- Exact division, including the collision convention, for any list of slots. -/
noncomputable def UnitaryMarkDivisions : Prop :=
  ∀ x : UnitaryMarkChoice W,
    (∀ c, unitaryDivClass q (unitaryMarkDivisor q W x) c = c) ∧
    (∀ X, unitaryDivScale q (unitaryMarkDivisor q W x) X =
      unitaryEndpointScale W.label (fun a ↦ ((x a).val : ℝ)) X) ∧
    ∀ F M, ∀ p ∈ unitaryMarkPrimes W x, p ∣ unitaryTupleNorm q M →
      unitaryMarkTest q W x F M = 0

omit [IsGalois ℚ E] in
include hs in
/-- All selected atoms have narrow class one, so even repeated labels
preserve the class vector of the box being divided. -/
theorem unitary_mark_divisions (hw : UnitaryMarkCompatible q pick W) :
    UnitaryMarkDivisions q W := by
  intro x
  refine ⟨fun c ↦ ?_, unitary_mark_scale q hs W x,
    fun F M p hp hd ↦ unitary_mark_test_collision q W x F M hp hd⟩
  funext i
  have ha (p : ↥(unitaryMarkPrimes W x)) :
      narrowClass (unitaryAtom q (unitaryMarkPlaces W x p) i) = 1 := by
    obtain ⟨a, he⟩ := (unitary_mem_mark_primes W x).mp p.property
    obtain ⟨hp, hv⟩ := unitary_mark_coherent_at pick W hw x a
    rw [← show (⟨(x a).val, (unitary_mem_mark_primes W x).mpr ⟨a, rfl⟩⟩ :
      ↥(unitaryMarkPrimes W x)) = p from Subtype.ext he, hv]
    by_cases h : i = W.label a
    · subst i
      rw [unitary_marking_atom hs]
      exact (pick _ hp).class_one _
    · exact narrowClass_multiplicative.1 _ (unitary_atom_ne q _ h)
  have hprod (P : Finset ↥(unitaryMarkPrimes W x)) (J : PrimeToIdeal (q i))
      (hJ : J.val = ∏ p ∈ P, (unitaryAtom q (unitaryMarkPlaces W x p) i).val) :
      narrowClass J = 1 := by
    induction P using Finset.induction_on generalizing J with
    | empty => exact narrowClass_multiplicative.1 J (hJ.trans (Finset.prod_empty))
    | @insert p P hp ih =>
      rw [Finset.prod_insert hp] at hJ
      let D := unitaryAtom q (unitaryMarkPlaces W x p) i
      let M : PrimeToIdeal (q i) := ⟨∏ a ∈ P, (unitaryAtom q (unitaryMarkPlaces W x a) i).val,
        Finset.prod_ne_zero_iff.mpr fun a _ ↦
          (unitaryAtom q (unitaryMarkPlaces W x a) i).property.1,
        IsCoprime.prod_left fun a _ ↦ (unitaryAtom q (unitaryMarkPlaces W x a) i).property.2⟩
      rw [narrowClass_multiplicative.2 D M J hJ, ha p, ih M rfl, one_mul]
  change (narrowClass (unitaryMarkDivisor q W x i))⁻¹ * c i = c i
  rw [hprod Finset.univ _ rfl, inv_one, one_mul]

variable (c : UnitaryLabels q) (X : ι → ℝ)

/-- The initial depth comparison is an independent bound on the remaining
marked box after the prescribed division, before filtering collisions. -/
noncomputable def UnitaryInitialDepth (D : α → Prop)
    (F : UnitaryMarkChoice (unitaryMarkSlice W D) → UnitaryTuple q → ℝ) (b : ℝ) : Prop :=
  let w := unitaryMarkSlice W D
  let v := unitaryMarkSlice W (fun a ↦ ¬ D a)
  ∀ x : UnitaryMarkChoice w,
    unitaryMarkedMeasure q I v c (unitaryDivScale q (unitaryMarkDivisor q w x) X)
      (fun _ ↦ F x) ≤ b

/-- An arbitrary deletion keeps all complementary marks and the same
class vector. The depth estimate is used only for the upper bound. -/
noncomputable def UnitaryMarkDeletionLaw (D : α → Prop) (ε : ℝ) : Prop :=
  let w := unitaryMarkSlice W D
  let v := unitaryMarkSlice W (fun a ↦ ¬ D a)
  UnitaryMarkDivisions q w ∧
  (∀ F : UnitaryMarkChoice w → UnitaryMarkChoice v → UnitaryTuple q → ℝ,
    unitaryMarkedMeasure q I W c X (fun z ↦ unitaryHitTest q w (fun a ↦ z a.val)
      (F (fun a ↦ z a.val) (fun a ↦ z a.val))) =
      ∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x *
        (unitaryDeletedRatio q I w c X x *
          unitaryMarkedMeasure q I v c (unitaryDivScale q (unitaryMarkDivisor q w x) X)
            (fun y M ↦ if ∀ p ∈ unitaryMarkPrimes w x, ¬ p ∣ unitaryTupleNorm q M
              then F x y M else 0))) ∧
  ∀ (F : UnitaryMarkChoice w → UnitaryTuple q → ℝ) (b : ℝ), 0 ≤ b →
    (∀ x M, 0 ≤ F x M) → UnitaryInitialDepth q I W c X D F b →
    unitaryMarkedMeasure q I W c X (fun z ↦ unitaryHitTest q w (fun a ↦ z a.val)
      (F (fun a ↦ z a.val))) ≤ (1 + ε) * b

omit [IsGalois ℚ E] in
include hs in
theorem unitary_mark_deletion_law (hw : UnitaryMarkCompatible q pick W)
    (D : α → Prop) {ε : ℝ}
    (hb : UnitaryDeletedBounds q I (unitaryMarkSlice W D) c X ε) :
    UnitaryMarkDeletionLaw q I W c X D ε := by
  let w := unitaryMarkSlice W D
  let v := unitaryMarkSlice W (fun a ↦ ¬ D a)
  have hd : UnitaryMarkDivisions q w :=
    unitary_mark_divisions q hs pick w fun a p ↦ hw a.val p
  have he (F : UnitaryMarkChoice w → UnitaryMarkChoice v → UnitaryTuple q → ℝ) :=
    unitary_marked_delete_pair q I W c X hs D F
  have hc (x : UnitaryMarkChoice (unitaryMarkSlice W D)) :
      unitaryDivClass q (unitaryMarkDivisor q (unitaryMarkSlice W D) x) c = c := (hd x).1 c
  dsimp only at he
  simp only [hc] at he
  refine ⟨hd, he, fun F b hb' hf hdepth ↦ ?_⟩
  rw [he (fun x _ ↦ F x)]
  calc
    _ ≤ ∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x * ((1 + ε) * b) := by
      refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_
        (unitary_mark_probability_nonneg w x)
      have hr : 0 ≤ unitaryDeletedRatio q I w c X x := by
        unfold unitaryDeletedRatio unitaryRatio
        exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (zero_le_one.trans (one_le_idealNorm _)))
      have hr' : unitaryDeletedRatio q I w c X x ≤ 1 + ε := by
        linarith only [(abs_le.mp (hb.2.1 x)).2]
      refine mul_le_mul hr' ?_ (unitary_marked_nonneg q I v _ _ _ fun _ M ↦ by
        split <;> first | exact hf x M | exact le_rfl) (hr.trans hr')
      · refine le_trans ?_ (hdepth x)
        unfold unitaryMarkedMeasure
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun M _ ↦
          Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ ?_) (Nat.cast_nonneg _)
        · dsimp only
          split
          · exact le_rfl
          · exact hf x M
        · exact Finset.prod_nonneg fun a _ ↦ inv_nonneg.mpr
            (unitary_mark_m_pos v a ⟨(y a).val, (y a).property⟩).le
    _ = _ := by
      rw [← Finset.sum_mul]
      have hsum : (∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x) = 1 := by
        convert hb.1 using 2
        exact Finset.ext fun _ ↦ by simp
      rw [hsum, one_mul]

variable (g : UnitaryFixed E S N block) (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ)
    (mesh : UnitaryMarkMesh κ δ) {ζ : ℝ}
    {a₀ b₀ : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a₀ i) (b₀ i))

/-- The final box for a fixed subset, with any earlier omitted marks
encoded by the prior divisor. The cell law uses full eligible sets. -/
noncomputable def UnitaryFinalBox {τ : Type} [Fintype τ] (w : UnitaryMarkWindows K S τ)
    (slot : τ → α) (ζ L ε C c₀ : ℝ) : Prop :=
  let t := (1 - unitaryScaleBeta N) * log L
  UnitaryMarkDivisions q w ∧ (∀ a, (w.window a).Nonempty) ∧
  (∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x) = 1 ∧
  ∃ r : UnitaryMarkCells w mesh,
    (∀ a p, UnitaryMeshBlock g L t (slot a) (r.base a p) ∧
      p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ∧
      unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ⊆ w.window a ∧
      UnitaryFinalContact g mesh L c₀ (slot a) (r.base a p) (r.cell a p)) ∧
    (∀ G : UnitaryMarkChoice w → ℝ,
      (∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x * G x) =
        ∑ z ∈ Finset.univ.image (unitaryFinalIndex mesh w r),
          unitaryFinalCellWeight mesh w E z *
            ∑ x ∈ unitaryFinalFibre mesh w r z, unitaryFinalPrimeWeight mesh w E z x * G x) ∧
    ∀ (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
      UnitaryMargins ℓ ζ (exp L) (unitaryDivScale q A X) →
      let c' := unitaryDivClass q A c
      let X' := unitaryDivScale q A X
      (∀ x : UnitaryMarkChoice w, UnitaryMargins ℓ (ζ / 2) (exp L)
        (unitaryDivScale q (unitaryMarkDivisor q w x) X')) ∧
      (∀ F : UnitaryMarkChoice w → UnitaryTuple q → ℝ, (∀ x J, |F x J| ≤ 1) →
        |unitaryMarkedMeasure q I w c' X' F -
          unitaryMarkMeshLaw w mesh q I A c X r F| ≤ C * δ + ε) ∧
      (∀ F : UnitaryTuple q → ℝ, (∀ J, |F J| ≤ 1) →
        |unitaryMarkAverage q I c' X' F -
          unitaryMarkMeshLaw w mesh q I A c X r (fun _ ↦ F)| ≤ C * δ + ε) ∧
      ∀ {Ω : Type} [Fintype Ω] {Γ : ℕ → Type} [∀ p, Fintype (Γ p)]
        (last : τ) (ω : (τ → ℝ × κ) → Ω → ℝ)
        (ξ : (τ → ℝ × κ) → ∀ p, Γ p → ℝ)
        (μ : (τ → ℝ × κ) → Ω → ∀ p, Γ p → ℝ)
        (F : UnitaryTuple q → ℝ) (b : ℝ), (∀ J, |F J| ≤ 1) →
        (∀ z ∈ Finset.univ.image (unitaryFinalIndex mesh w r),
          UnitaryFinalLastContact (unitaryFinalCell E S mesh (z last).1 (z last).2)
            (ω z) (ξ z) (μ z)) →
        (∀ z ∈ Finset.univ.image (unitaryFinalIndex mesh w r),
          UnitaryFinalLastContact (unitaryFinalCell E S mesh (z last).1 (z last).2)
            (ω z) (ξ z) (μ z) →
          (∑ x ∈ unitaryFinalFibre mesh w r z, unitaryFinalPrimeWeight mesh w E z x *
            unitaryMarkMeshDivided w mesh q I A c X r (fun _ ↦ F) x) ≤
            b * ∑ x ∈ unitaryFinalFibre mesh w r z, unitaryFinalPrimeWeight mesh w E z x) →
        unitaryMarkAverage q I c' X' F ≤ b + (C * δ + ε)

include hs h hp hi in
/-- A common threshold serves all partial restorations. The geometric
last-contact law and the conditional test comparison are separate inputs
to `unitary_mark_final_compare` on the displayed partition. -/
theorem unitary_mark_final_handoff (ht : UnitaryChebotarev) (hz : 0 < ζ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    ∃ (C : (α → Prop) → ℝ) (c₀ : ℝ), (∀ D, 0 < C D) ∧ 0 < c₀ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
        ∀ W : UnitaryMarkWindows K S α, UnitaryMarkCompatible q pick W →
          (∀ a, W.window a = unitaryFixedSlot g L ((1 - unitaryScaleBeta N) * log L) a) →
          ∀ D, UnitaryFinalBox q I g ℓ mesh (unitaryMarkSlice W D) Subtype.val ζ L ε (C D) c₀ := by
  obtain ⟨c₀, hc₀, hcell⟩ := unitary_mark_final_cells (K := K) g mesh ht
  choose C hc hmesh using fun D : α → Prop ↦
    unitary_mark_final_mesh (κ := κ) q I hs g ℓ h hp hi hz D
  refine ⟨C, c₀, hc, hc₀, fun ε he ↦ ?_⟩
  filter_upwards [hcell, Filter.eventually_all.mpr fun D ↦ hmesh D ε he,
    unitary_mark_final_scales q hs g ℓ hz he] with L hcellL hmeshL hscale
  intro W hw hW D
  let w := unitaryMarkSlice W D
  obtain ⟨r, hr, _⟩ := hcellL.2 W hW D
  have hn := (hscale W hW D).1
  refine ⟨unitary_mark_divisions q hs pick w (fun a p ↦ hw a.val p), hn,
    unitary_mark_probability_sum w hn, r, hr, unitary_mark_final_partition mesh w r
      (fun a p ↦ (hr a p).2.1), ?_⟩
  intro A c X hx
  obtain ⟨_, hdiv, htests⟩ := hmeshL D W hW A c X hx
  have hest := htests δ mesh r hδ hδ'
  refine ⟨hdiv, hest.1, hest.2, ?_⟩
  intro Ω _ Γ _ last ω ξ μ F b hF hlaw hcompare
  exact unitary_mark_final_compare mesh w r last ω ξ μ (fun a p ↦ (hr a p).2.1) hn
    (unitaryMarkMeshDivided w mesh q I A c X r (fun _ ↦ F)) _ b _ (hest.2 F hF)
    hlaw hcompare

variable {m : ℕ} (V : UnitaryMarkWindows K S (Fin m × α))

/-- One marked measure covers every initial deletion and every
intervening deletion, including the empty tail. -/
noncomputable def UnitaryRoundHandoff (d : ℕ) (ζ s L ε C C₀ M : ℝ) : Prop :=
  UnitaryRoundBounds q I ℓ N ζ V L ε C ∧
  UnitaryDeletionGrid (N := N) V d s L ε ∧
  (∀ (x : UnitaryMarkChoice V) (k : Fin m), ∃ R,
    UnitaryListScales g L (s * (1 + unitaryScaleBeta N / 2)^k.val) R ∧
    ∀ i, (x (k,i)).val ∈ unitaryWindow (unitarySplit E \ (S : Set ℕ)) (R i) (2 * R i)) ∧
  ∀ (c : UnitaryLabels q) (X : ι → ℝ), UnitaryMargins ℓ ζ (exp L) X →
    (∀ D : Fin m × α → Prop, UnitaryMarkDeletionLaw q I V c X D ε) ∧
    ∀ (k : ℕ), k < m → ∀ (P : α → Prop) (D : Finset (Fin m × α)),
      D ⊆ unitaryIntervening k d →
        UnitaryTransitionBounds q I c X V ℓ ζ L ε C₀ M k P (fun i ↦ i ∈ D)

variable [Algebra B E]
    (R : ι → Type) [∀ i, Field (R i)] [∀ i, NumberField (R i)]
    [∀ i, Algebra (K i) (R i)] [∀ i, Algebra (R i) E]
    (ha : ∀ i, UnitaryArtin (q i) (R i))

include hs h hp hi in
/-- The same concrete choice of base and labeled places supplies every
round and the final mesh. The estimates are uniform over classes, scales,
deleted subsets and active slots. The initial depth comparison must be
supplied for the chosen grid at `s L`. The output gives no bound by
`u L`. The geometric local law and its test comparison are separate. -/
theorem unitary_mark_handoff (ht : UnitaryChebotarev) (hz : 0 < ζ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (label : α → ι)
    {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) (ho : u =o[atTop] log)
    {d : ℕ} (hd : 1 + unitaryScaleBeta N / 2 < 0.9 * (1 + unitaryScaleBeta N / 2)^d) :
    let choosePlace := unitaryMarkingChoice (E := E) B R ha hs
    ∃ (m : ℝ → ℕ) (s : ℝ → ℝ) (C C₀ M c₀ : ℝ) (Cfinal : (α → Prop) → ℝ),
      0 < C ∧ 0 < C₀ ∧ 0 < M ∧ 0 < c₀ ∧ (∀ D, 0 < Cfinal D) ∧
      Tendsto s atTop atTop ∧
      Tendsto (fun L : ℝ ↦ (m L : ℝ) * (L ^ (-(1/2:ℝ)) + L ^ (-unitaryScaleBeta N)) +
        ∑ k ∈ Finset.range (m L), exp (-3 * (unitaryScaleBeta N / 2) *
          (s L * (1 + unitaryScaleBeta N / 2)^k))) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
        0 < s L ∧ s L * (1 + unitaryScaleBeta N / 2)^(m L) = (1 - unitaryScaleBeta N) * log L ∧
        (∀ p : ℕ → α → Fin 2 → ℕ,
          (∀ k < m L, ∀ i j, p k i j = 1 ∨
            p k i j ∈ unitaryFixedSlot g L (s L * (1 + unitaryScaleBeta N / 2)^k) i) →
          (∑ k ∈ Finset.range (m L), ∑ i, ∑ j, log (p k i j : ℝ)) < ε * L) ∧
        ∃ (V : UnitaryMarkWindows K S (Fin (m L) × α)) (W : UnitaryMarkWindows K S α),
          V.label = (fun a ↦ label a.2) ∧ W.label = label ∧
          V.window = (fun a ↦ unitaryFixedSlot g L
            (s L * (1 + unitaryScaleBeta N / 2)^a.1.val) a.2) ∧
          (∀ a, W.window a = unitaryFixedSlot g L ((1 - unitaryScaleBeta N) * log L) a) ∧
          UnitaryMarkCompatible q choosePlace V ∧ UnitaryMarkCompatible q choosePlace W ∧
          UnitaryRoundHandoff q I g ℓ V d ζ (s L) L ε C C₀ M ∧
          ∀ D, UnitaryFinalBox q I g ℓ mesh (unitaryMarkSlice W D) Subtype.val
            ζ L ε (Cfinal D) c₀ := by
  intro choosePlace
  obtain ⟨m, s, C, C₀, M, hc, hc₀, hm, hs', herr, hround⟩ :=
    unitary_mark_deletion_limits q I hs g ℓ h hp hi hz hu ho hd
  obtain ⟨Cfinal, c₀, hcf, hcontact, hfinal⟩ :=
    unitary_mark_final_handoff q I hs choosePlace g ℓ mesh h hp hi ht hz hδ hδ'
  refine ⟨m, s, C, C₀, M, c₀, Cfinal, hc, hc₀, hm, hcontact, hcf, hs', herr, fun ε he ↦ ?_⟩
  filter_upwards [hround ε he, hfinal ε he, hs'.eventually (unitary_mark_round_cost g he),
    eventually_gt_atTop (0 : ℝ)] with L hL hf hcost hpos
  obtain ⟨hstart, hend, hdata⟩ := hL
  obtain ⟨U, hu', hw, hplace⟩ := unitary_mark_coherent (B := B) R ha hs g label
    hpos hstart (m L + 1)
  let f := fun a : Fin (m L) × α ↦ (a.1.castSucc, a.2)
  let V : UnitaryMarkWindows K S (Fin (m L) × α) :=
    ⟨fun a ↦ U.label (f a), fun a ↦ U.window (f a), fun a ↦ U.eligible (f a),
      fun a b hab ↦ U.separate (f a) (f b) fun e ↦ hab
        (Prod.ext (Fin.ext (congrArg (fun z ↦ z.1.val) e)) (congrArg (fun z ↦ z.2) e)),
      fun a ↦ U.place (f a), fun a ↦ U.linear (f a), fun a ↦ U.labeled (f a)⟩
  have hv : V.window = (fun a ↦ unitaryFixedSlot g L
      (s L * (1 + unitaryScaleBeta N / 2)^a.1.val) a.2) :=
    funext fun a ↦ congrFun hw (f a)
  have hV : UnitaryMarkCompatible q choosePlace V := fun a p ↦ hplace (f a) p
  obtain ⟨W, hW, hlabel, hlast⟩ := unitary_mark_final_grid g hend U hw
  have hW' : UnitaryMarkCompatible q choosePlace W := by
    intro a p
    obtain ⟨hp', hp''⟩ := hlast a p
    obtain ⟨he', he''⟩ := hplace (Fin.last (m L), a) ⟨p.val, hp'⟩
    exact ⟨he', hp''.trans (he''.trans (congrArg _ (hlabel a).symm))⟩
  obtain ⟨hb, hgrid, hscales, htrans⟩ := hdata V hv
  refine ⟨hstart, hend, hcost (m L) L hpos, V, W, funext fun a ↦ congrFun hu' (f a),
    funext fun a ↦ (hlabel a).trans (congrFun hu' (Fin.last (m L), a)), hv, hW,
    hV, hW', ⟨hb, hgrid, hscales, ?_⟩, hf W hW' hW⟩
  intro c X hx
  exact ⟨fun D ↦ unitary_mark_deletion_law q I hs choosePlace V c X hV D
    (((hb.2.2 c X hx).2.2.2 D).1), htrans c X hx⟩

end Manin
