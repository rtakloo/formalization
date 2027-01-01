import Manin.UnitaryMarkHandoff

/-! §§33–34. The initial scale and the marked boxes use the same fixed grid.
The geometric estimate at the preliminary cutoff is an input to the deletion bound. -/

namespace Manin

open NumberField Real Filter Topology Asymptotics
open scoped Classical nonZeroDivisors

/-- The two initial inequalities and the round count from the fixed grid. -/
def UnitaryInitialGrid (N m : ℕ) (u s L : ℝ) : Prop :=
  u / (1 + unitaryScaleBeta N / 2) < s ∧ s ≤ u ∧
    (m : ℝ) ≤ log (log L) / log (1 + unitaryScaleBeta N / 2)

/-- The preliminary depth cutoff is no larger than the chosen initial cutoff. -/
theorem unitary_mark_initial_threshold {u s L : ℝ} (hL : 0 ≤ L) (hs : s ≤ u) :
    L * exp (-u) / 2 ≤ L * exp (-s) / 2 :=
  div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hs)) hL) (by norm_num)

section Depth

variable {ι α : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (W : UnitaryMarkWindows K S α) (c : UnitaryLabels q) (X : ι → ℝ)

/-- For each deleted subset the geometric bound is imposed on the remaining
marked measure before collision filtering, at the preliminary cutoff. -/
noncomputable def UnitaryInitialComparison (u s L ε : ℝ) : Prop :=
  ∀ (D : α → Prop) (F : ℝ → UnitaryMarkChoice (unitaryMarkSlice W D) → UnitaryTuple q → ℝ)
    (b : ℝ), 0 ≤ b →
    (∀ x M, 0 ≤ F (L * exp (-s) / 2) x M) →
    Antitone F →
    UnitaryInitialDepth q I W c X D (F (L * exp (-u) / 2)) b →
    unitaryMarkedMeasure q I W c X (fun z ↦
      unitaryHitTest q (unitaryMarkSlice W D) (fun a ↦ z a.val)
        (F (L * exp (-s) / 2) (fun a ↦ z a.val))) ≤ (1 + ε) * b

/-- A decreasing depth test carries the preliminary estimate through the
exact deletion law, including its collision restriction and weight error. -/
theorem unitary_mark_initial_comparison {u s L ε : ℝ}
    (hcut : L * exp (-u) / 2 ≤ L * exp (-s) / 2)
    (hlaw : ∀ D, UnitaryMarkDeletionLaw q I W c X D ε) :
    UnitaryInitialComparison q I W c X u s L ε := by
  intro D F b hb hF hmono hdepth
  apply (hlaw D).2.2 (F (L * exp (-s) / 2)) b hb hF
  intro x
  refine le_trans ?_ (hdepth x)
  unfold unitaryMarkedMeasure
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun M _ ↦
    Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hmono hcut x M) ?_) (Nat.cast_nonneg _)
  exact Finset.prod_nonneg fun a _ ↦ inv_nonneg.mpr
    (unitary_mark_m_pos (unitaryMarkSlice W (fun a ↦ ¬ D a)) a ⟨(y a).val, (y a).property⟩).le

end Depth

section Grid

variable {ι α : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
variable {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))
    (hs : ∀ i, UnitaryRaySupport (q i) S)
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {block : α → ℕ} (g : UnitaryFixed E S N block)

include h hp hi hs in
/-- A single grid works for each error tolerance, every admissible
scale vector, every class and every coherent choice of labeled places. -/
theorem unitary_mark_grid_limits_bracketed {κ : Type} [Fintype κ]
    (ℓ : κ → (ι → ℝ) →L[ℝ] ℝ) {ζ : ℝ} (hz : 0 < ζ)
    {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) (ho : u =o[atTop] log)
    {d : ℕ} (hd : 1 + unitaryScaleBeta N / 2 < 0.9 * (1 + unitaryScaleBeta N / 2)^d) :
    ∃ (m : ℝ → ℕ) (s : ℝ → ℝ), Tendsto s atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
        UnitaryInitialGrid N (m L) (u L) (s L) L ∧
        s L * (1 + unitaryScaleBeta N / 2)^(m L) = (1 - unitaryScaleBeta N) * log L ∧
        ∀ W : UnitaryMarkWindows K S (Fin (m L) × α),
          W.window = (fun a ↦ unitaryFixedSlot g L
            (s L * (1 + unitaryScaleBeta N / 2)^a.1.val) a.2) →
          (∀ a, (W.window a).Nonempty ∧ L ^ unitaryScaleBeta N ≤ log (unitaryLeast (W.window a))) ∧
          (∑ a, (unitaryMarkM W a)⁻¹) < ε ∧
          (∑ a, (unitaryLeast (W.window a) : ℝ)⁻¹) < ε ∧
          (∀ x y : UnitaryMarkChoice W, unitaryMass (unitaryMarkPairPrimes W x y) < ε) ∧
          ∀ (c : UnitaryLabels q) (X : ι → ℝ), UnitaryMargins ℓ ζ (exp L) X →
            (∀ x : UnitaryMarkChoice W, UnitaryMargins ℓ (ζ / 2) (exp L)
              (unitaryDivScale q (unitaryMarkDivisor q W x) X)) ∧
            (∀ x y : UnitaryMarkChoice W, UnitaryMargins ℓ (ζ / 2) (exp L)
              (unitaryDivScale q (unitaryPrescription q (unitaryMarkPairPlaces W x y)) X)) ∧
            UnitaryMarkMomentBounds q I W c X ε := by
  obtain ⟨m, s, ht, hg⟩ := unitary_fixed_grid g hu ho hd
  refine ⟨m, s, ht, fun ε he ↦ ?_⟩
  obtain ⟨T, δ, hδ, hT⟩ := unitary_mark_moments_uniform q I h hp hi hs he
  let r := min δ (ε / 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have htop : Tendsto (fun L ↦ exp L ^ (ζ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hz)).comp tendsto_exp_atTop
  have htop' := Filter.eventually_all.mpr fun i ↦ htop.eventually (eventually_ge_atTop (T i))
  filter_upwards [hg r hr, ht.eventually (unitary_mark_grid_margins q hs g ℓ hz),
    htop', eventually_gt_atTop (0 : ℝ)] with L hL hm hT' hpos
  refine ⟨⟨hL.1.1, hL.1.2.1, hL.1.2.2.2⟩, hL.1.2.2.1, fun W hw ↦ ?_⟩
  have hn (a : Fin (m L) × α) :
      (W.window a).Nonempty ∧ L ^ unitaryScaleBeta N ≤ log (unitaryLeast (W.window a)) := by
    rw [hw]
    exact ⟨⟨_, (hL.2.2.1 _ a.1.isLt a.2).1⟩, (hL.2.2.1 _ a.1.isLt a.2).2⟩
  have h₁ : (∑ a, (unitaryMarkM W a)⁻¹) < r := by
    rw [Fintype.sum_prod_type]
    simp only [unitaryMarkM, hw]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ ∑ i, (unitaryMass (unitaryFixedSlot g L
      (s L * (1 + unitaryScaleBeta N / 2)^k) i))⁻¹) (m L)).trans_lt hL.2.2.2.1
  have h₂ : (∑ a, (unitaryLeast (W.window a) : ℝ)⁻¹) < r := by
    rw [Fintype.sum_prod_type]
    simp only [hw]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ ∑ i, (unitaryLeast (unitaryFixedSlot g L
      (s L * (1 + unitaryScaleBeta N / 2)^k) i) : ℝ)⁻¹) (m L)).trans_lt hL.2.2.2.2.1
  have hne := fun a ↦ (hn a).1
  have hr' : r < ε := (min_le_right _ _).trans_lt (half_lt_self he)
  refine ⟨hn, h₁.trans hr', h₂.trans hr', fun x y ↦
    (unitary_mark_pair_mass W hne x y).trans_lt (by linarith [(lt_min_iff.mp h₂).2]),
    fun c X hx ↦ ?_⟩
  obtain ⟨h₃, h₄⟩ := hm (m L) (exp L) X (one_lt_exp_iff.mpr hpos) hx W (by rw [log_exp, hw])
  exact ⟨h₃, h₄, hT W c X hne (lt_min_iff.mp h₁).1 (lt_min_iff.mp h₂).1
    (fun x i ↦ (hT' i).trans ((h₃ x).1 i).1) (fun x y i ↦ (hT' i).trans ((h₄ x y).1 i).1)⟩

end Grid

section Rounds

variable {ι α : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (W : UnitaryMarkWindows K S α) (c : UnitaryLabels q) (X : ι → ℝ)
    (hs : ∀ i, UnitaryRaySupport (q i) S)
variable {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))

include hs h hp hi in
private theorem initial_deleted_threshold_aux {ε : ℝ} (he : 0 < ε) :
    ∃ T : ι → ℝ, ∀ (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ),
      T ≤ unitaryDivScale q A X →
      |unitaryRatio q I A c (unitaryDivClass q A c) X - 1| ≤ ε := by
  let β := UnitaryTuple q × UnitaryLabels q × (ι → ℝ)
  let Y := fun z : β ↦ unitaryDivScale q z.1 z.2.2
  have ht := unitary_ratio q I h hp hi hs (fun z : β ↦ z.1) (fun z ↦ z.2.1)
    (fun z ↦ unitaryDivClass q z.1 z.2.1) (fun z ↦ z.2.2) (tendsto_comap (f := Y))
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_comap.mp
    (Metric.tendsto_nhds.mp ht ε he))
  refine ⟨T, fun A c X hx ↦ ?_⟩
  have hl := hT _ hx (A, c, X) rfl
  rw [Real.dist_eq] at hl
  exact hl.le

private theorem initial_deleted_bounds_aux (hw : ∀ i, (W.window i).Nonempty) {ε : ℝ}
    (hr : ∀ x : UnitaryMarkChoice W, |unitaryDeletedRatio q I W c X x - 1| ≤ ε) :
    UnitaryDeletedBounds q I W c X ε := by
  have hp' := unitary_mark_probability_sum W hw
  refine ⟨hp', hr, ?_⟩
  rw [← hp', ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : UnitaryMarkChoice W, unitaryMarkProbability W x * ε := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← mul_sub_one, abs_mul, abs_of_nonneg (unitary_mark_probability_nonneg W x)]
      exact mul_le_mul_of_nonneg_left (hr x) (unitary_mark_probability_nonneg W x)
    _ = ε := by rw [← Finset.sum_mul, hp', one_mul]

variable {κ : Type} [Fintype κ] (ℓ : κ → (ι → ℝ) →L[ℝ] ℝ) {ζ : ℝ}

omit [Fintype κ] in
include hs in
private theorem initial_slice_margins_aux {L : ℝ} (hL : 0 < L) (hx : UnitaryMargins ℓ ζ (exp L) X)
    {η : ℝ}
    (hm : ∀ (B : ℝ) (X D : ι → ℝ), 1 < B → UnitaryMargins ℓ ζ B X →
      (∀ i, 1 ≤ D i ∧ log (D i) ≤ η * log B) →
      UnitaryMargins ℓ (ζ / 2) B (fun i ↦ X i / D i))
    (hw : ∀ a, (W.window a).Nonempty)
    (hl : ∀ x : UnitaryMarkChoice W, (∑ p ∈ unitaryMarkPrimes W x, log (p : ℝ)) < η * L)
    (D : α → Prop) (x : UnitaryMarkChoice (unitaryMarkSlice W D)) :
    UnitaryMargins ℓ (ζ / 2) (exp L)
      (unitaryDivScale q (unitaryMarkDivisor q (unitaryMarkSlice W D) x) X) := by
  let w := unitaryMarkSlice W D
  let y : UnitaryMarkChoice W := fun a ↦
    if ha : D a then x ⟨a, ha⟩ else ⟨_, (hw a).choose_spec⟩
  have hsub : unitaryMarkPrimes w x ⊆ unitaryMarkPrimes W y := by
    intro p hp'
    obtain ⟨a, rfl⟩ := (unitary_mem_mark_primes w x).mp hp'
    exact (unitary_mem_mark_primes W y).mpr ⟨a.val, by simp [y, a.property]⟩
  have hcost : (∑ p ∈ unitaryMarkPrimes w x, log (p : ℝ)) ≤ η * L := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_).trans (hl y).le
    exact fun p hp' _ ↦ log_nonneg (by exact_mod_cast (unitary_mark_eligible W y p hp').1.one_lt.le)
  rw [unitaryMarkDivisor, unitary_mark_scale q hs]
  apply hm _ X _ (one_lt_exp_iff.mpr hL) hx
  intro i
  let f := fun a ↦ if w.label a = i then ((x a).val : ℝ) else 1
  have hf (a : {a // D a}) : 1 ≤ f a := by
    dsimp only [f]
    split
    · exact_mod_cast (w.eligible a _ (x a).property).1.one_lt.le
    · exact le_rfl
  change 1 ≤ ∏ a, f a ∧ log (∏ a, f a) ≤ _
  refine ⟨?_, ?_⟩
  · exact Finset.prod_const_one.symm.trans_le (Finset.prod_le_prod
      (fun _ _ ↦ zero_le_one) (fun a _ ↦ hf a))
  rw [log_prod _ _ (fun a _ ↦ (zero_lt_one.trans_le (hf a)).ne'), log_exp]
  rw [unitaryMarkPrimes, Finset.sum_image (unitary_mark_injective w x).injOn] at hcost
  refine (Finset.sum_le_sum (fun a _ ↦ ?_)).trans hcost
  dsimp only [f]
  split
  · exact le_rfl
  · rw [log_one]
    exact log_nonneg (by exact_mod_cast (w.eligible a _ (x a).property).1.one_lt.le)

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {block : α → ℕ} (g : UnitaryFixed E S N block)

private theorem initial_round_prime_aux {m k : ℕ} {L s : ℝ} (hL : 0 < L) (hs' : 0 < s)
    (hf : s * (1 + unitaryScaleBeta N / 2)^m = (1 - unitaryScaleBeta N) * log L)
    (hk : k < m) (i : α) {p : ℕ}
    (hp' : p ∈ unitaryFixedSlot g L (s * (1 + unitaryScaleBeta N / 2)^k) i) :
    exp (L ^ unitaryScaleBeta N) < (p : ℝ) := by
  have hr : 1 < 1 + unitaryScaleBeta N / 2 :=
    lt_add_of_pos_right _ (half_pos (unitary_beta_range N).1)
  have ht := (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hr hk) hs').trans_eq hf
  have ht' : 0 ≤ s * (1 + unitaryScaleBeta N / 2)^k :=
    mul_nonneg hs'.le (pow_nonneg (zero_lt_one.trans hr).le _)
  have hb : g.b i ≤ 1 := (g.bounds i).2.2.trans (sub_le_self _
    (by unfold unitaryBlockStart unitaryBlockWidth; positivity))
  have hlog := (unitary_slot_bounds hp').2.1
  have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr (unitary_slot_bounds hp').1.1.1.pos
  apply (lt_log_iff_exp_lt hpos).mp
  refine lt_of_lt_of_le ?_ hlog
  rw [rpow_def_of_pos hL, ← exp_log hL, log_exp, ← exp_add, exp_lt_exp]
  nlinarith only [ht, mul_le_mul_of_nonneg_right hb ht']

include hs h hp hi in
/-- The same grids work at every tolerance. Each round also retains
the dyadic scale witnesses for every choice of the marked primes. -/
theorem unitary_mark_round_limits_bracketed (hz : 0 < ζ)
    {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) (ho : u =o[atTop] log)
    {d : ℕ} (hd : 1 + unitaryScaleBeta N / 2 < 0.9 * (1 + unitaryScaleBeta N / 2)^d) :
    ∃ (m : ℝ → ℕ) (s : ℝ → ℝ) (C : ℝ), 0 < C ∧ Tendsto s atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
        UnitaryInitialGrid N (m L) (u L) (s L) L ∧
        0 < s L ∧ s L * (1 + unitaryScaleBeta N / 2)^(m L) = (1 - unitaryScaleBeta N) * log L ∧
        (∀ p : ℕ → α → Fin 2 → ℕ,
          (∀ k < m L, ∀ i d, p k i d = 1 ∨
            p k i d ∈ unitaryFixedSlot g L (s L * (1 + unitaryScaleBeta N / 2)^k) i) →
          (∑ k ∈ Finset.range (m L), ∑ i, ∑ d, log (p k i d : ℝ)) < ε * L) ∧
        ∀ V : UnitaryMarkWindows K S (Fin (m L) × α),
          V.window = (fun i ↦ unitaryFixedSlot g L
            (s L * (1 + unitaryScaleBeta N / 2)^i.1.val) i.2) →
          UnitaryRoundBounds q I ℓ N ζ V L ε C ∧
          ∀ (x : UnitaryMarkChoice V) (k : Fin (m L)), ∃ R,
            UnitaryListScales g L (s L * (1 + unitaryScaleBeta N / 2)^k.val) R ∧
            ∀ i, (x (k,i)).val ∈ unitaryWindow (unitarySplit E \ (S : Set ℕ)) (R i) (2 * R i) := by
  obtain ⟨m, s, ht, hg⟩ := unitary_mark_grid_limits_bracketed q I h hp hi hs g ℓ hz hu ho hd
  obtain ⟨C, hc, hb⟩ := unitary_unused_mass q hs h
  obtain ⟨η, hη, hm⟩ := unitary_margin_loss ℓ hz
  refine ⟨m, s, C, hc, ht, fun ε he ↦ ?_⟩
  obtain ⟨T, hT⟩ := initial_deleted_threshold_aux q I hs h hp hi he
  have htop : Tendsto (fun L ↦ exp L ^ (ζ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (half_pos hz)).comp tendsto_exp_atTop
  have htop' := Filter.eventually_all.mpr fun i ↦ htop.eventually (eventually_ge_atTop (T i))
  filter_upwards [hg ε he, ht.eventually (unitary_mark_grid_loss (K := K) g (lt_min he hη)),
    ht.eventually (unitary_mark_round_cost g he), ht.eventually (eventually_gt_atTop 0),
    htop', eventually_gt_atTop (0 : ℝ)] with L hgrid hcost hpad hpos htopL hL
  refine ⟨hgrid.1, hpos, hgrid.2.1, hpad (m L) L hL, fun V hv ↦ ?_⟩
  have hdata := hgrid.2.2 V hv
  have hn := fun i ↦ (hdata.1 i).1
  have hl (x y : UnitaryMarkChoice V) := hcost (m L) L hL V hv x y
  refine ⟨⟨fun i ↦ ⟨hn i, fun p hp' ↦ ?_⟩, fun x y ↦
    (hl x y).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hL.le), ?_⟩, ?_⟩
  · rw [hv] at hp'
    exact initial_round_prime_aux g hL hpos hgrid.2.1 i.1.isLt i.2 hp'
  · intro c X hx
    obtain ⟨_, hpair, hmoment⟩ := hdata.2.2.2.2 c X hx
    refine ⟨hmoment, fun F hF ↦
      (unitary_mark_forget_error q I V c X F hF).trans hmoment.2.2.2, hpair, fun D ↦ ?_⟩
    have hsingle (x : UnitaryMarkChoice V) :
        (∑ p ∈ unitaryMarkPrimes V x, log (p : ℝ)) < η * L := by
      rw [← unitary_mark_diagonal_primes]
      exact (hl x x).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hL.le)
    have hdiv := initial_slice_margins_aux q V X hs ℓ hL hx hm hn hsingle D
    have hX (i : ι) := (rpow_pos_of_pos (exp_pos L) ζ).trans_le (hx.1 i).1
    exact ⟨initial_deleted_bounds_aux q I _ c X (fun i ↦ hn i.val)
      (fun x ↦ hT _ c X fun i ↦ (htopL i).trans ((hdiv x).1 i).1), hdiv,
      hb _ _ X hX (fun i ↦ hn i.val) (fun i ↦ hn i.val)⟩
  · intro x k
    refine unitary_list_scales g (fun i ↦ (x (k,i)).val) fun i ↦ ?_
    rw [← congrFun hv (k,i)]
    exact (x (k,i)).property

end Rounds

section Deletion

variable {ι α : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (hs : ∀ i, UnitaryRaySupport (q i) S)
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {block : α → ℕ} (g : UnitaryFixed E S N block)
variable {κ : Type} [Fintype κ] (ℓ : κ → (ι → ℝ) →L[ℝ] ℝ)
    {a₀ b₀ : ι → ℝ} {ζ : ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a₀ i) (b₀ i))

include hs h hp hi in
/-- One grid and one set of constants serve every transition. The
supplied slot predicate selects the active factor. No depth hypothesis
enters the arithmetic estimates. -/
theorem unitary_mark_deletion_limits_bracketed (hz : 0 < ζ)
    {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) (ho : u =o[atTop] log)
    {d : ℕ} (hd : 1 + unitaryScaleBeta N / 2 < 0.9 * (1 + unitaryScaleBeta N / 2)^d) :
    ∃ (m : ℝ → ℕ) (s : ℝ → ℝ) (C C₀ B : ℝ),
      0 < C ∧ 0 < C₀ ∧ 0 < B ∧ Tendsto s atTop atTop ∧
      Tendsto (fun L : ℝ ↦ (m L : ℝ) * (L ^ (-(1/2:ℝ)) + L ^ (-unitaryScaleBeta N)) +
        ∑ k ∈ Finset.range (m L), exp (-3 * (unitaryScaleBeta N / 2) *
          (s L * (1 + unitaryScaleBeta N / 2)^k))) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
        UnitaryInitialGrid N (m L) (u L) (s L) L ∧
        0 < s L ∧ s L * (1 + unitaryScaleBeta N / 2)^(m L) = (1 - unitaryScaleBeta N) * log L ∧
        ∀ V : UnitaryMarkWindows K S (Fin (m L) × α),
          V.window = (fun i ↦ unitaryFixedSlot g L
            (s L * (1 + unitaryScaleBeta N / 2)^i.1.val) i.2) →
          UnitaryRoundBounds q I ℓ N ζ V L ε C ∧
          UnitaryDeletionGrid (N := N) V d (s L) L ε ∧
          (∀ (x : UnitaryMarkChoice V) (k : Fin (m L)), ∃ R,
            UnitaryListScales g L (s L * (1 + unitaryScaleBeta N / 2)^k.val) R ∧
            ∀ i, (x (k,i)).val ∈ unitaryWindow (unitarySplit E \ (S : Set ℕ)) (R i) (2 * R i)) ∧
          ∀ (c : UnitaryLabels q) (X : ι → ℝ), UnitaryMargins ℓ ζ (exp L) X →
            ∀ (k : ℕ), k < m L → ∀ (P : α → Prop) (D : Finset (Fin (m L) × α)),
              D ⊆ unitaryIntervening k d →
                UnitaryTransitionBounds q I c X V ℓ ζ L ε C₀ B k P (fun i ↦ i ∈ D) := by
  obtain ⟨m, s, C, hc, ht, hg⟩ := unitary_mark_round_limits_bracketed q I hs h hp hi ℓ g hz hu ho hd
  obtain ⟨C₀, B, hC₀, hB, hb⟩ := unitary_mark_transition_uniform (α := α) q I hs ℓ h hp hi hz
  have hm : ∀ᶠ L in atTop, (m L : ℝ) ≤ log (log L) / log (1 + unitaryScaleBeta N / 2) :=
    (hg 1 zero_lt_one).mono fun _ hL ↦ hL.1.2.2
  refine ⟨m, s, C, C₀, B, hc, hC₀, hB, ht,
    unitary_round_error (unitary_beta_range N).1 ht m hm, fun ε he ↦ ?_⟩
  filter_upwards [hg ε he, hb, ht.eventually (unitary_mark_tail (K := K) g hd he),
    eventually_gt_atTop (1 : ℝ)] with L hL hbound htail hL'
  obtain ⟨hinit, hstart, hend, _, hdata⟩ := hL
  refine ⟨hinit, hstart, hend, fun V hv ↦ ?_⟩
  obtain ⟨hw, hlist⟩ := hdata V hv
  obtain ⟨hf, hlo⟩ := unitary_mark_depth_scales hL' hstart hend
  refine ⟨hw, ⟨hf, hlo, unitary_initial_deletion_count d, fun x k _ ↦
    ⟨unitary_deletion_count k d, htail (m L) L (zero_lt_one.trans hL') V hv x k⟩⟩,
    hlist, fun c X hx k _ P D _ ↦ hbound (m L) N V ε C he hw c X hx k P (fun i ↦ i ∈ D)⟩

end Deletion

variable {ι α κ σ : Type} [Fintype ι] [Fintype α] [Fintype κ] [Fintype σ]
    {B E : Type} [Field B] [NumberField B] [Field E] [NumberField E] [IsGalois ℚ E]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Algebra B (K i)]
    {S : Finset ℕ} {N : ℕ} {block : α → ℕ} {δ : ℝ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (hs : ∀ i, UnitaryRaySupport (q i) S)

variable (g : UnitaryFixed E S N block) (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ)
    (mesh : UnitaryMarkMesh κ δ) {ζ : ℝ}
    {a₀ b₀ : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a₀ i) (b₀ i))

variable [Algebra B E]
    (R : ι → Type) [∀ i, Field (R i)] [∀ i, NumberField (R i)]
    [∀ i, Algebra (K i) (R i)] [∀ i, Algebra (R i) E]
    (ha : ∀ i, UnitaryArtin (q i) (R i))

include hs h hp hi in
/-- The initial scale, the deletion law and the terminal mesh share the
same fixed grid. The depth estimate at the preliminary cutoff and the
geometric final contact and test comparison remain inputs. -/
theorem unitary_mark_handoff_bracketed (ht : UnitaryChebotarev) (hz : 0 < ζ)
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
        UnitaryInitialGrid N (m L) (u L) (s L) L ∧
        L * exp (-u L) / 2 ≤ L * exp (-s L) / 2 ∧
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
          (∀ (c : UnitaryLabels q) (X : ι → ℝ), UnitaryMargins ℓ ζ (exp L) X →
            UnitaryInitialComparison q I V c X (u L) (s L) L ε) ∧
          ∀ D, UnitaryFinalBox q I g ℓ mesh (unitaryMarkSlice W D) Subtype.val
            ζ L ε (Cfinal D) c₀ := by
  intro choosePlace
  obtain ⟨m, s, C, C₀, M, hc, hc₀, hm, hs', herr, hround⟩ :=
    unitary_mark_deletion_limits_bracketed q I hs g ℓ h hp hi hz hu ho hd
  obtain ⟨Cfinal, c₀, hcf, hcontact, hfinal⟩ :=
    unitary_mark_final_handoff q I hs choosePlace g ℓ mesh h hp hi ht hz hδ hδ'
  refine ⟨m, s, C, C₀, M, c₀, Cfinal, hc, hc₀, hm, hcontact, hcf, hs', herr, fun ε he ↦ ?_⟩
  filter_upwards [hround ε he, hfinal ε he, hs'.eventually (unitary_mark_round_cost g he),
    eventually_gt_atTop (0 : ℝ)] with L hL hf hcost hpos
  obtain ⟨hinit, hstart, hend, hdata⟩ := hL
  have hcut := unitary_mark_initial_threshold hpos.le hinit.2.1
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
  have hdelete (c : UnitaryLabels q) (X : ι → ℝ) (hx : UnitaryMargins ℓ ζ (exp L) X)
      (D : Fin (m L) × α → Prop) : UnitaryMarkDeletionLaw q I V c X D ε :=
    unitary_mark_deletion_law q I hs choosePlace V c X hV D (((hb.2.2 c X hx).2.2.2 D).1)
  refine ⟨hinit, hcut, hstart, hend, hcost (m L) L hpos, V, W, funext fun a ↦ congrFun hu' (f a),
    funext fun a ↦ (hlabel a).trans (congrFun hu' (Fin.last (m L), a)), hv, hW,
    hV, hW', ⟨hb, hgrid, hscales, ?_⟩, ?_, hf W hW' hW⟩
  · intro c X hx
    exact ⟨hdelete c X hx, htrans c X hx⟩
  · intro c X hx
    exact unitary_mark_initial_comparison q I V c X hcut (hdelete c X hx)

end Manin
