import Manin.UnitaryMarkRounds
import Manin.UnitaryMarkMesh
import Manin.UnitaryFrameScale
import Manin.UnitaryMarkEnlarged

/-! §34. The final scale is the grid endpoint, one step beyond the
rounds indexed by `Fin m`. We keep each factor and position as a distinct
slot. Only the background scales use left endpoints. -/

namespace Manin
open NumberField Real Filter Topology
open scoped Classical nonZeroDivisors

variable {ι α κ : Type} [Fintype ι] [Fintype α] [Fintype κ]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {S : Finset ℕ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {block : α → ℕ} {δ : ℝ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (hs : ∀ i, UnitaryRaySupport (q i) S)
    (g : UnitaryFixed E S N block) (W : UnitaryMarkWindows K S α)
    (mesh : UnitaryMarkMesh κ δ)

/-- Full eligible cell, including primes that a later restriction may discard. -/
noncomputable def unitaryFinalCell (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (S : Finset ℕ) (mesh : UnitaryMarkMesh κ δ) (Q : ℝ) (j : κ) : Finset ℕ :=
  unitaryWindow (unitarySplit E \ (S : Set ℕ)) (mesh.left j * Q) (mesh.right j * Q)

variable {τ : Type} [Fintype τ] (w : UnitaryMarkWindows K S τ)
    (r : UnitaryMarkCells w mesh)

/-- The share of a vector of cells in the product of full window laws. -/
noncomputable def unitaryFinalShare (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (x : UnitaryMarkChoice w) : ℝ :=
  ∏ a, unitaryMass (unitaryFinalCell E S mesh (r.base a (x a)) (r.cell a (x a))) /
    unitaryMarkM w a

/-- Conditioning on a cell replaces the window normalizer by the full
cell mass, with the share of that cell retained in the outer weight. -/
theorem unitary_mark_final_weights (x : UnitaryMarkChoice w)
    (hx : ∀ a, (x a).val ∈ unitaryFinalCell E S mesh (r.base a (x a)) (r.cell a (x a))) :
    unitaryMarkProbability w x = unitaryFinalShare mesh w r E x *
      ∏ a, unitaryContactWeight
        (unitaryFinalCell E S mesh (r.base a (x a)) (r.cell a (x a))) (x a).val := by
  rw [unitaryMarkProbability, unitaryFinalShare, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hm : 0 < unitaryMass (unitaryFinalCell E S mesh (r.base a (x a)) (r.cell a (x a))) := by
    refine Finset.sum_pos (fun p hp ↦ inv_pos.mpr (Nat.cast_pos.mpr ?_)) ⟨_, hx a⟩
    exact (unitary_mem_window.mp hp).2.1.1.1.pos
  rw [unitaryContactWeight, if_pos (hx a)]
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (w.eligible a _ (x a).property).1.pos
  have hw := unitary_mark_m_pos w a ⟨_, (x a).property⟩
  field_simp
  ring

/-- Each coordinate cost is bounded by the log of the entire prescription. -/
private theorem final_divisor_cost (D : UnitaryTuple q) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hD : unitaryTupleNorm q D = ∏ p ∈ P, p) (i : ι) :
    log (idealNorm (D i)) ≤ ∑ p ∈ P, log (p : ℝ) := by
  have hn : (∏ j, idealNorm (D j)) = ∏ p ∈ P, (p : ℝ) := by
    simp only [idealNorm]
    rw [← Nat.cast_prod, ← Nat.cast_prod]
    exact congrArg (fun t : ℕ ↦ (t : ℝ)) hD
  refine (Finset.single_le_sum (f := fun j ↦ log (idealNorm (D j)))
    (fun j _ ↦ log_nonneg (one_le_idealNorm _)) (Finset.mem_univ i)).trans_eq ?_
  rw [← log_prod _ _ (fun j _ ↦ (zero_lt_one.trans_le (one_le_idealNorm (D j))).ne'),
    hn, log_prod _ _ (fun p hp ↦ (Nat.cast_pos.mpr (hP p hp).pos).ne')]

variable (D : α → Prop) {L t : ℝ}

/-- Extract the last windows from the same choice of places on the grid
extended through round `m`. No choice is repeated at the final scale. -/
theorem unitary_mark_final_grid {m : ℕ} {s : ℝ}
    (hf : s * (1 + unitaryScaleBeta N / 2)^m = (1 - unitaryScaleBeta N) * log L)
    (V : UnitaryMarkWindows K S (Fin (m + 1) × α))
    (hv : V.window = fun i ↦ unitaryFixedSlot g L
      (s * (1 + unitaryScaleBeta N / 2)^i.1.val) i.2) :
    ∃ W : UnitaryMarkWindows K S α,
      (∀ a, W.window a = unitaryFixedSlot g L ((1 - unitaryScaleBeta N) * log L) a) ∧
      (∀ a, W.label a = V.label (Fin.last m, a)) ∧
      ∀ a (p : ↥(W.window a)), ∃ hp : p.val ∈ V.window (Fin.last m, a),
        W.place a p = V.place (Fin.last m, a) ⟨p.val, hp⟩ := by
  refine ⟨⟨fun a ↦ V.label (Fin.last m, a), fun a ↦ V.window (Fin.last m, a),
    fun a ↦ V.eligible (Fin.last m, a),
    fun a b h ↦ V.separate _ _ (fun e ↦ h (congrArg Prod.snd e)),
    fun a ↦ V.place (Fin.last m, a), fun a ↦ V.linear (Fin.last m, a),
    fun a ↦ V.labeled (Fin.last m, a)⟩, ?_, fun _ ↦ rfl, fun _ p ↦ ⟨p.property, rfl⟩⟩
  intro a
  exact (congrFun hv (Fin.last m, a)).trans (congrArg (fun t ↦ unitaryFixedSlot g L t a) hf)

/-- Count both divisions in each active slot, padding the omitted slots by
one. The resulting bound also covers a repeated prime counted only once. -/
private theorem final_pair_cost (hw : ∀ a, W.window a = unitaryFixedSlot g L t a)
    {η : ℝ} (hcost : ∀ p : ℕ → α → Fin 2 → ℕ,
      (∀ k < 1, ∀ i d, p k i d = 1 ∨
        p k i d ∈ unitaryFixedSlot g L (t * (1 + unitaryScaleBeta N / 2)^k) i) →
      (∑ k ∈ Finset.range 1, ∑ i, ∑ d, log (p k i d : ℝ)) < η * L)
    (x y : UnitaryMarkChoice (unitaryMarkSlice W D)) :
    (∑ p ∈ unitaryMarkPairPrimes (unitaryMarkSlice W D) x y, log (p : ℝ)) < η * L := by
  let v := unitaryMarkSlice W D
  let p : ℕ → α → Fin 2 → ℕ := fun _ i d ↦
    if h : D i then if d = 0 then (x ⟨i,h⟩).val else (y ⟨i,h⟩).val else 1
  have hp := hcost p (by
    intro k hk i d
    have hk' : k = 0 := by omega
    rw [hk', pow_zero, mul_one, ← hw]
    by_cases hi : D i
    · right
      simp only [p, dif_pos hi]
      split
      · exact (x ⟨i,hi⟩).property
      · exact (y ⟨i,hi⟩).property
    · exact Or.inl (dif_neg hi))
  have hnonneg (i : α) (d : Fin 2) : 0 ≤ log (p 0 i d : ℝ) := by
    apply log_nonneg
    by_cases hi : D i
    · simp only [p, dif_pos hi]
      split
      · exact_mod_cast (W.eligible i _ (x ⟨i,hi⟩).property).1.one_lt.le
      · exact_mod_cast (W.eligible i _ (y ⟨i,hi⟩).property).1.one_lt.le
    · simp [p, hi]
  apply lt_of_le_of_lt _ hp
  rw [Finset.sum_range_one]
  let f := fun i : α ↦ ∑ d, log (p 0 i d : ℝ)
  have he : (∑ i : {i // D i}, f i.val) ≤ ∑ i, f i := by
    rw [← Finset.sum_image Subtype.val_injective.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ ↦ Finset.sum_nonneg fun d _ ↦ hnonneg i d)
  refine le_trans ?_ he
  rw [unitaryMarkPairPrimes, Finset.sum_biUnion]
  · refine Finset.sum_le_sum fun a _ ↦ ?_
    simp [f, Fin.sum_univ_two, p, a.property]
    by_cases h : (x a).val = (y a).val
    · rw [h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton]
      exact le_add_of_nonneg_right (log_nonneg
        (by exact_mod_cast (v.eligible a _ (y a).property).1.one_lt.le))
    · rw [Finset.sum_insert (by simpa using h), Finset.sum_singleton]
  · intro a _ b _ h
    exact (v.separate a b h).mono
      (by simp [Finset.insert_subset_iff, (x a).property, (y a).property])
      (by simp [Finset.insert_subset_iff, (x b).property, (y b).property])

variable {σ : Type} [Fintype σ] (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ) {ζ : ℝ}

include hs in
/-- At the grid endpoint the reciprocal sums still vanish. The half
margin applies to every partial restoration and to a second selection
in the same slots. -/
theorem unitary_mark_final_scales (hz : 0 < ζ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop,
      let t := (1 - unitaryScaleBeta N) * log L
      ∀ W : UnitaryMarkWindows K S α, (∀ a, W.window a = unitaryFixedSlot g L t a) →
      ∀ D : α → Prop,
        let w := unitaryMarkSlice W D
        (∀ a, (w.window a).Nonempty) ∧
        (∑ a, (unitaryMarkM w a)⁻¹) < ε ∧
        (∑ a, (unitaryLeast (w.window a) : ℝ)⁻¹) < ε ∧
        ∀ X : ι → ℝ, UnitaryMargins ℓ ζ (exp L) X →
          (∀ x : UnitaryMarkChoice w, UnitaryMargins ℓ (ζ / 2) (exp L)
            (unitaryDivScale q (unitaryMarkDivisor q w x) X)) ∧
          (∀ x y : UnitaryMarkChoice w, UnitaryMargins ℓ (ζ / 2) (exp L)
            (unitaryDivScale q (unitaryPrescription q (unitaryMarkPairPlaces w x y)) X)) := by
  obtain ⟨C, _, hc⟩ := g.control
  obtain ⟨η, hη, hm⟩ := unitary_margin_loss ℓ hz
  have hb := unitary_beta_range N
  have ht := tendsto_log_atTop.const_mul_atTop (sub_pos.mpr hb.2)
  filter_upwards [ht.eventually hc, ht.eventually (unitary_mark_round_cost g hη),
    ht.eventually (eventually_gt_atTop (C / ε)), ht.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (1 : ℝ)] with L hc' hcost hsmall ht' hL
  intro t W hw D w
  have hL' := zero_lt_one.trans hL
  have ht₀ : 0 < t := ht'
  have hbound := hc' 1 L (unitaryScaleBeta N) (by
    intro k hk
    have hk' : k = 0 := by omega
    rw [hk', pow_zero, mul_one]
    exact ⟨(exp_le_exp.mpr (mul_le_of_le_one_left (log_pos hL).le
      (sub_le_self _ hb.1.le))).trans_eq (exp_log hL'), le_rfl⟩)
  simp only [Finset.sum_range_one, pow_zero, mul_one] at hbound
  have hsmall' : C / t < ε := (div_lt_iff₀ ht₀).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hsmall)
  have hsum (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∑ i : {i // D i}, f i.val) ≤ ∑ i, f i := by
    rw [← Finset.sum_image Subtype.val_injective.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ ↦ hf i)
  refine ⟨fun a ↦ ?_, ?_, ?_, fun X hx ↦ ?_⟩
  · change (W.window a.val).Nonempty
    rw [hw]
    simpa only [unitaryFixedSlot, pow_zero, mul_one] using (hbound.1 0 (by decide) a.val).1
  · refine lt_of_le_of_lt (hsum (fun i ↦ (unitaryMarkM W i)⁻¹)
      (fun i ↦ inv_nonneg.mpr (by
        unfold unitaryMarkM unitaryMass
        exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)))) ?_
    simp only [unitaryMarkM, hw, unitaryFixedSlot]
    exact hbound.2.1.trans_lt hsmall'
  · refine lt_of_le_of_lt (hsum (fun i ↦ (unitaryLeast (W.window i) : ℝ)⁻¹)
      (fun i ↦ inv_nonneg.mpr (Nat.cast_nonneg _))) ?_
    simp only [hw, unitaryFixedSlot]
    exact hbound.2.2.trans_lt hsmall'
  · have hlog := final_pair_cost g W D hw (hcost 1 L hL')
    have hdiv (A : UnitaryTuple q) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
        (hn : unitaryTupleNorm q A = ∏ p ∈ P, p) (hc : (∑ p ∈ P, log (p : ℝ)) < η * L) :
        UnitaryMargins ℓ (ζ / 2) (exp L) (unitaryDivScale q A X) := by
      refine hm _ X _ (one_lt_exp_iff.mpr hL') hx fun i ↦
        ⟨one_le_idealNorm _, (final_divisor_cost q A P hp hn i).trans ?_⟩
      rw [log_exp]
      exact hc.le
    constructor
    · intro x
      refine hdiv _ _ (fun p hp ↦ (unitary_mark_eligible w x p hp).1)
        (unitary_mark_divisor_norm q w hs x) ?_
      rw [← unitary_mark_diagonal_primes]
      exact hlog x x
    · intro x y
      exact hdiv _ _ (fun p hp ↦ (unitary_mark_pair_eligible w x y p hp).1)
        (unitary_prescription_norm q hs (unitary_mark_pair_eligible w x y) _
          (unitary_mark_pair_linear w x y)) (hlog x y)

/-- The prime marginal on every full cell at the final scale. The
restriction estimate uses the original cell in both normalizers. -/
def UnitaryFinalContact (L c : ℝ) (i : α) (Q : ℝ) (j : κ) : Prop :=
  let U := unitaryFinalCell E S mesh Q j
  U ⊆ unitaryFixedSlot g L ((1 - unitaryScaleBeta N) * log L) i ∧
    UnitaryContactBounds U c Q ∧
    (∀ p, unitaryContactWeight U p ≤ (2 / c) * (log Q / Q)) ∧
    ∀ V : Finset ℕ, V ⊆ U →
      (∑ p ∈ V, unitaryContactWeight U p) ≤ 1 ∧
      ∀ f : ℕ → ℝ, (∀ p ∈ U, 0 ≤ f p) →
        (∑ p ∈ V, unitaryContactWeight U p * f p) ≤
          2 / (U.card : ℝ) * ∑ p ∈ U, f p

/-- The same constant works for every position and factor copy, even
when a later application retains only one factor or a partial list. -/
theorem unitary_mark_final_cells (ht : UnitaryChebotarev) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,
      let t := (1 - unitaryScaleBeta N) * log L
      (∀ R, UnitaryListScales g L t R → ∀ i j,
        UnitaryFinalContact g mesh L c i (R i) j) ∧
      ∀ W : UnitaryMarkWindows K S α, (∀ a, W.window a = unitaryFixedSlot g L t a) →
      ∀ D : α → Prop,
        let w := unitaryMarkSlice W D
        ∃ r : UnitaryMarkCells w mesh,
          (∀ a p, UnitaryMeshBlock g L t a.val (r.base a p) ∧
            p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ∧
            unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ⊆ w.window a ∧
            UnitaryFinalContact g mesh L c a.val (r.base a p) (r.cell a p)) ∧
          ∀ x : UnitaryMarkChoice w, unitaryMarkProbability w x =
            unitaryFinalShare mesh w r E x * ∏ a, unitaryContactWeight
              (unitaryFinalCell E S mesh (r.base a (x a)) (r.cell a (x a))) (x a).val := by
  obtain ⟨c, hc, h⟩ := unitary_mesh_contact ht g mesh.left mesh.right
    mesh.lower mesh.strict mesh.upper
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with L hL hl
  intro t
  have hpos : 0 ≤ t := mul_nonneg (sub_nonneg.mpr (unitary_beta_range N).2.le)
    (log_nonneg hl)
  have hcell := hL t hpos le_rfl
  refine ⟨fun R hR i j ↦ hcell i (R i) (unitary_list_mesh g hR i) j, ?_⟩
  intro W hw D w
  obtain ⟨r, hr⟩ := unitary_mark_mesh_slots w mesh g L Subtype.val (fun _ ↦ t)
    (fun a ↦ hw a.val)
  refine ⟨r, fun a p ↦ ⟨(hr a p).1, (hr a p).2.1, (hr a p).2.2,
    hcell a.val _ (hr a p).1 _⟩, ?_⟩
  exact fun x ↦ unitary_mark_final_weights mesh w r x (fun a ↦ (hr a (x a)).2.1)

variable {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))

include hs h hp hi in
/-- Uniform comparison at the final scale for a fixed subset of the
labeled slots. The prior divisor may be the omitted primes. The marked
test can depend on all selected primes. For the original box the test
depends only on its tuple, with any prior marks fixed as parameters. -/
theorem unitary_mark_final_mesh (hz : 0 < ζ) (D : α → Prop) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      let t := (1 - unitaryScaleBeta N) * log L
      ∀ W : UnitaryMarkWindows K S α, (∀ a, W.window a = unitaryFixedSlot g L t a) →
      let w := unitaryMarkSlice W D
      ∀ (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
        UnitaryMargins ℓ ζ (exp L) (unitaryDivScale q A X) →
        let c' := unitaryDivClass q A c
        let X' := unitaryDivScale q A X
        (∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x) = 1 ∧
        (∀ x : UnitaryMarkChoice w, UnitaryMargins ℓ (ζ / 2) (exp L)
          (unitaryDivScale q (unitaryMarkDivisor q w x) X')) ∧
        ∀ (δ : ℝ) (mesh : UnitaryMarkMesh κ δ) (r : UnitaryMarkCells w mesh),
          0 ≤ δ → δ ≤ 1 →
          (∀ F : UnitaryMarkChoice w → UnitaryTuple q → ℝ, (∀ x J, |F x J| ≤ 1) →
            |unitaryMarkedMeasure q I w c' X' F -
              unitaryMarkMeshLaw w mesh q I A c X r F| ≤ C * δ + ε) ∧
          (∀ F : UnitaryTuple q → ℝ, (∀ J, |F J| ≤ 1) →
            |unitaryMarkAverage q I c' X' F -
              unitaryMarkMeshLaw w mesh q I A c X r (fun _ ↦ F)| ≤ C * δ + ε) := by
  obtain ⟨C, hc, hmesh⟩ := unitary_mark_mesh_marked (α := {i // D i}) (κ := κ)
    q I hs h hp hi
  refine ⟨C, hc, fun ε he ↦ ?_⟩
  obtain ⟨T, hT⟩ := hmesh (ε / 2) (half_pos he)
  obtain ⟨U, d, hd, hU⟩ := unitary_mark_moments_uniform q I h hp hi hs (half_pos he)
  have htop : Tendsto (fun L ↦ exp L ^ (ζ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hz)).comp tendsto_exp_atTop
  have htop' := Filter.eventually_all.mpr fun i ↦ htop.eventually (eventually_ge_atTop ((T ⊔ U) i))
  filter_upwards [unitary_mark_final_scales q hs g ℓ hz hd, htop'] with L hL hlarge
  intro t W hw w A c X hx c' X'
  obtain ⟨hn, hm, hl, hdiv⟩ := hL W hw D
  obtain ⟨hsingle, hpair⟩ := hdiv X' hx
  have hs' (x : UnitaryMarkChoice w) :
      T ⊔ U ≤ unitaryDivScale q (unitaryMarkDivisor q w x) X' :=
    fun i ↦ (hlarge i).trans ((hsingle x).1 i).1
  have hmoment := hU w c' X' hn hm hl (fun x ↦ le_sup_right.trans (hs' x))
    (fun x y i ↦ ((le_sup_right : U ≤ T ⊔ U) i).trans
      ((hlarge i).trans ((hpair x y).1 i).1))
  refine ⟨?_, hsingle, fun δ mesh r hlo hhi ↦ ?_⟩
  · convert unitary_mark_probability_sum w hn using 2
    exact Finset.ext fun _ ↦ by simp
  have hmark := hT w δ mesh r A c X hlo hhi hn (fun x ↦ le_sup_left.trans (hs' x))
  constructor
  · exact fun F hF ↦ (hmark F hF).trans (add_le_add_left (half_le_self he.le) _)
  · intro F hF
    refine (abs_sub_le _ (unitaryMarkedMeasure q I w c' X' (fun _ ↦ F)) _).trans ?_
    rw [abs_sub_comm (unitaryMarkAverage q I c' X' F)]
    exact (add_le_add ((unitary_mark_forget_error q I w c' X' F hF).trans hmoment.2.2.2)
      (hmark (fun _ ↦ F) (fun _ ↦ hF))).trans_eq (by ring)

/-- The vector of dyadic endpoints and relative cells, retaining every
slot, including slots with a common field label. -/
noncomputable def unitaryFinalIndex (x : UnitaryMarkChoice w) : τ → ℝ × κ :=
  fun a ↦ (r.base a (x a), r.cell a (x a))

/-- The fibre over a fixed vector of cells. -/
noncomputable def unitaryFinalFibre (z : τ → ℝ × κ) : Finset (UnitaryMarkChoice w) :=
  Finset.univ.filter fun x ↦ unitaryFinalIndex mesh w r x = z

/-- The arithmetic weight of a vector of cells. -/
noncomputable def unitaryFinalCellWeight (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (z : τ → ℝ × κ) : ℝ :=
  ∏ a, unitaryMass (unitaryFinalCell E S mesh (z a).1 (z a).2) / unitaryMarkM w a

/-- Conditional weights for the selected primes at fixed endpoints. -/
noncomputable def unitaryFinalPrimeWeight (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (z : τ → ℝ × κ) (x : UnitaryMarkChoice w) : ℝ :=
  ∏ a, unitaryContactWeight (unitaryFinalCell E S mesh (z a).1 (z a).2) (x a).val

/-- On an attained vector of cells the fibre is the entire product
of eligible sets. Uniqueness uses both half-open endpoint conventions. -/
theorem unitary_mark_final_fibre (x y : UnitaryMarkChoice w)
    (he : ∀ a (p : ↥(w.window a)),
      p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p)) :
    x ∈ unitaryFinalFibre mesh w r (unitaryFinalIndex mesh w r y) ↔
      ∀ a, (x a).val ∈ unitaryFinalCell E S mesh (r.base a (y a)) (r.cell a (y a)) := by
  rw [unitaryFinalFibre, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  constructor
  · intro h a
    have ha := congrFun h a
    change (r.base a (x a), r.cell a (x a)) = (r.base a (y a), r.cell a (y a)) at ha
    obtain ⟨hQ, hj⟩ := Prod.mk.inj ha
    rw [← hQ, ← hj]
    exact he a (x a)
  · intro h
    funext a
    have hb (p : ↥(w.window a)) (j : κ) (hp : (x a).val ∈ unitaryFinalCell E S mesh
        (r.base a p) j) :
        unitaryMarkEndpoint (x a).val = r.base a p ∧
          mesh.left j ≤ (x a).val / r.base a p ∧ (x a).val / r.base a p < mesh.right j := by
      obtain ⟨n, hn⟩ := r.dyadic a p
      have hpos : 0 < r.base a p := by rw [hn]; positivity
      obtain ⟨_, _, hlo, hhi⟩ := unitary_mem_window.mp hp
      refine ⟨?_, (le_div_iff₀ hpos).mpr hlo, (div_lt_iff₀ hpos).mpr hhi⟩
      have hl := (le_mul_of_one_le_left hpos.le (mesh.lower j)).trans hlo
      have hu := hhi.trans_le (mul_le_mul_of_nonneg_right (mesh.upper j) hpos.le)
      rw [hn] at hl hu ⊢
      exact unitary_mark_endpoint_eq hl hu
    obtain ⟨h₁, hx⟩ := hb (x a) _ (he a (x a))
    obtain ⟨h₂, hy⟩ := hb (y a) _ (h a)
    have hQ := h₁.symm.trans h₂
    rw [hQ] at hx
    obtain ⟨j, _, hu⟩ := mesh.cover ((x a).val / r.base a (y a))
      ((mesh.lower _).trans hy.1) (hy.2.trans_le (mesh.upper _))
    exact Prod.ext hQ ((hu _ hx).trans (hu _ hy).symm)

/-- Group by dyadic endpoints and cells with the same law before any
restriction. A collision can be assigned test value zero on the fibre. -/
theorem unitary_mark_final_partition
    (he : ∀ a (p : ↥(w.window a)),
      p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p))
    (G : UnitaryMarkChoice w → ℝ) :
    (∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x * G x) =
      ∑ z ∈ Finset.univ.image (unitaryFinalIndex mesh w r),
        unitaryFinalCellWeight mesh w E z *
          ∑ x ∈ unitaryFinalFibre mesh w r z, unitaryFinalPrimeWeight mesh w E z x * G x := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun x hx ↦ Finset.mem_image_of_mem (unitaryFinalIndex mesh w r) hx)
    (fun x ↦ unitaryMarkProbability w x * G x)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [← (Finset.mem_filter.mp hx).2, unitary_mark_final_weights mesh w r x
    (fun a ↦ he a (x a)), mul_assoc]
  rfl

/-- The geometric last-contact input at a fixed background and a fixed
ordinary list. The coset law may depend on the prime. The factorization
is imposed on the full eligible set before restrictions. -/
def UnitaryFinalLastContact {Ω : Type} [Fintype Ω] {Γ : ℕ → Type} [∀ p, Fintype (Γ p)]
    (U : Finset ℕ) (ω : Ω → ℝ) (ξ : ∀ p, Γ p → ℝ)
    (μ : Ω → ∀ p, Γ p → ℝ) : Prop :=
  (∀ y, 0 ≤ ω y) ∧ (∑ y, ω y) = 1 ∧
  ∀ p ∈ U, (∀ v, 0 ≤ ξ p v) ∧ (∑ v, ξ p v) = 1 ∧
    ∀ y v, μ y p v = ω y * unitaryContactWeight U p * ξ p v

/-- Combine the independent comparison of a test average on each full
cell with the arithmetic approximation. The comparison is taken after
averaging over the divided box, with exact reinsertion and collisions
in the test. The geometric law and its comparison are separate inputs. -/
theorem unitary_mark_final_compare
    {Ω : Type} [Fintype Ω] {Γ : ℕ → Type} [∀ p, Fintype (Γ p)]
    (last : τ) (ω : (τ → ℝ × κ) → Ω → ℝ)
    (ξ : (τ → ℝ × κ) → ∀ p, Γ p → ℝ)
    (μ : (τ → ℝ × κ) → Ω → ∀ p, Γ p → ℝ)
    (he : ∀ a (p : ↥(w.window a)),
      p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p))
    (hw : ∀ a, (w.window a).Nonempty)
    (G : UnitaryMarkChoice w → ℝ) (A b ε : ℝ)
    (ha : |A - ∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x * G x| ≤ ε)
    (hlaw : ∀ z ∈ Finset.univ.image (unitaryFinalIndex mesh w r),
      UnitaryFinalLastContact (unitaryFinalCell E S mesh (z last).1 (z last).2)
        (ω z) (ξ z) (μ z))
    (hcompare : ∀ z ∈ Finset.univ.image (unitaryFinalIndex mesh w r),
      UnitaryFinalLastContact (unitaryFinalCell E S mesh (z last).1 (z last).2)
        (ω z) (ξ z) (μ z) →
      (∑ x ∈ unitaryFinalFibre mesh w r z, unitaryFinalPrimeWeight mesh w E z x * G x) ≤
        b * ∑ x ∈ unitaryFinalFibre mesh w r z, unitaryFinalPrimeWeight mesh w E z x) :
    A ≤ b + ε := by
  have hsum := unitary_mark_final_partition mesh w r he (fun _ ↦ 1)
  simp only [mul_one, unitary_mark_probability_sum w hw] at hsum
  have hbound : (∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x * G x) ≤ b := by
    rw [unitary_mark_final_partition mesh w r he G, ← mul_one b, hsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    rw [mul_left_comm b]
    apply mul_le_mul_of_nonneg_left (hcompare z hz (hlaw z hz))
    refine Finset.prod_nonneg fun a _ ↦ div_nonneg ?_ (unitary_mark_m_pos w a (hw a)).le
    unfold unitaryMass
    exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans ha)).trans (add_le_add_right hbound _)

end Manin
