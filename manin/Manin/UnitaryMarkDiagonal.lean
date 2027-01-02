import Manin.UnitaryMarkInitial

/-! §33. The preliminary tail bound at fixed relative cutoffs gives a
single slowly increasing parameter for all admissible boxes. -/

namespace Manin

open NumberField Real Filter Topology Asymptotics
open scoped Classical nonZeroDivisors

/-- Each fixed positive relative cutoff has a uniform tail estimate. The
first failed integer stage controls both the error and the growth of the cutoff. -/
theorem unitary_mark_depth_diagonal {β : Type} (admissible : ℝ → β → Prop)
    (mass : β → ℝ → ℝ)
    (hpre : ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
      ∀ y, admissible L y → mass y (r * L) ≤ ε) :
    ∃ u : ℝ → ℝ, Tendsto u atTop atTop ∧ u =o[atTop] log ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
        ∀ y, admissible L y → mass y (L * exp (-u L) / 2) ≤ ε := by
  let good (L : ℝ) (n : ℕ) := (n : ℝ)^2 ≤ log L ∧
    ∀ y, admissible L y → mass y (L * exp (-(n : ℝ)) / 2) ≤ (n : ℝ)⁻¹
  have hgood (n : ℕ) (hn : 0 < n) : ∀ᶠ L in atTop, good L n := by
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop ((n : ℝ)^2)),
      hpre (exp (-(n : ℝ)) / 2) (half_pos (exp_pos _)) _ (inv_pos.mpr hn')] with L hlog hmass
    refine ⟨hlog, fun y hy ↦ ?_⟩
    rw [show L * exp (-(n : ℝ)) / 2 = exp (-(n : ℝ)) / 2 * L by ring]
    exact hmass y hy
  have hbad (L : ℝ) : ∃ n : ℕ, ¬ good L (n + 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (log L)
    refine ⟨n, fun h ↦ ?_⟩
    have hlog := h.1
    rw [Nat.cast_add, Nat.cast_one] at hlog
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let k (L : ℝ) := Nat.find (hbad L)
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.2 fun n ↦ ?_
    have hsmall := eventually_all.mpr fun i : Fin n ↦ hgood (i.val + 1) (Nat.succ_pos _)
    filter_upwards [hsmall] with L hL
    exact le_of_not_gt fun h ↦ Nat.find_spec (hbad L) (hL ⟨k L, h⟩)
  have hk' : ∀ᶠ L in atTop, good L (k L) := by
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with L hL
    have h := not_not.mp (Nat.find_min (hbad L) (show k L - 1 < k L by omega))
    rwa [Nat.sub_add_cancel hL] at h
  refine ⟨fun L ↦ (k L : ℝ), tendsto_natCast_atTop_atTop.comp hk, ?_, fun ε he ↦ ?_⟩
  · refine isLittleO_iff_nat_mul_le.mpr fun n ↦ ?_
    filter_upwards [hk', hk.eventually (eventually_ge_atTop n)] with L hL hn
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (Nat.cast_nonneg _)).trans
      ((sq (k L : ℝ)).symm.le.trans (hL.1.trans (le_abs_self _)))
  · filter_upwards [hk', (tendsto_inverse_atTop_nhds_zero_nat.comp hk).eventually
      (gt_mem_nhds he)] with L hL hε
    exact fun y hy ↦ (hL.2 y hy).trans (le_of_lt hε)

section Depth

/-- For each ideal tuple, retain the finite contact cosets, their product
weights and the depth of the corresponding frame. -/
structure UnitaryDepthLaw (β : Type) where
  Ω : β → Type
  support : ∀ J, Finset (Ω J)
  weight : ∀ J, Ω J → ℝ
  depth : ∀ J, Ω J → ℝ
  nonneg : ∀ J z, 0 ≤ weight J z
  total : ∀ J, ∑ z ∈ support J, weight J z = 1

/-- The strict depth tail within each tuple, before averaging over the box. -/
noncomputable def unitaryDepthTest {β : Type} (law : UnitaryDepthLaw β) (t : ℝ) (J : β) : ℝ :=
  ∑ z ∈ law.support J, if t < law.depth J z then law.weight J z else 0

theorem unitary_mark_depth_range {β : Type} (law : UnitaryDepthLaw β) (t : ℝ) (J : β) :
    0 ≤ unitaryDepthTest law t J ∧ unitaryDepthTest law t J ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun z _ ↦ ?_, le_trans (Finset.sum_le_sum fun z _ ↦ ?_)
    (law.total J).le⟩
  · split
    · exact law.nonneg J z
    · exact le_rfl
  · split
    · exact le_rfl
    · exact law.nonneg J z

/-- The strict tail decreases with the cutoff. -/
theorem unitary_mark_depth_antitone {β : Type} (law : UnitaryDepthLaw β) :
    Antitone (unitaryDepthTest law) := by
  intro t r h J
  refine Finset.sum_le_sum fun z _ ↦ ?_
  split
  · rename_i hr
    rw [if_pos (h.trans_lt hr)]
  · split
    · exact law.nonneg J z
    · exact le_rfl

variable {ι σ : Type} [Fintype ι] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ) (ζ : ℝ) (law : UnitaryDepthLaw (UnitaryTuple q))

/-- Equation (prelim) at half the margin, for each fixed ray class vector. -/
def UnitaryPreliminaryDepth : Prop :=
  ∀ (c : UnitaryLabels q) (r : ℝ), 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
    ∀ X, UnitaryMargins ℓ (ζ / 2) (exp L) X →
      unitaryMarkAverage q I c X (unitaryDepthTest law (r * L)) ≤ ε

/-- Equation (initial) with the same cutoff for all classes and scales. -/
theorem unitary_mark_preliminary_diagonal (hpre : UnitaryPreliminaryDepth q I ℓ ζ law) :
    ∃ u : ℝ → ℝ, Tendsto u atTop atTop ∧ u =o[atTop] log ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
        ∀ (c : UnitaryLabels q) X, UnitaryMargins ℓ (ζ / 2) (exp L) X →
          unitaryMarkAverage q I c X (unitaryDepthTest law (L * exp (-u L) / 2)) ≤ ε := by
  let admissible (L : ℝ) (y : UnitaryLabels q × (ι → ℝ)) :=
    UnitaryMargins ℓ (ζ / 2) (exp L) y.2
  let mass (y : UnitaryLabels q × (ι → ℝ)) (t : ℝ) :=
    unitaryMarkAverage q I y.1 y.2 (unitaryDepthTest law t)
  obtain ⟨u, hu, ho, hmass⟩ := unitary_mark_depth_diagonal admissible mass (by
    intro r hr ε he
    filter_upwards [eventually_all.mpr (fun c ↦ hpre c r hr ε he)] with L hL
    exact fun y hy ↦ hL y.1 y.2 hy)
  exact ⟨u, hu, ho, fun ε he ↦ (hmass ε he).mono fun _ hL c X hx ↦ hL (c, X) hx⟩

end Depth

section Application

variable {ι α σ : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ) (ζ : ℝ) (law : UnitaryDepthLaw (UnitaryTuple q))

/-- The remaining density error is for the complementary windows on the
divided box. The full-window error in the round bounds has different data. -/
def UnitaryInitialSliceError (V : UnitaryMarkWindows K S α) (c : UnitaryLabels q)
    (X : ι → ℝ) (η : ℝ) : Prop :=
  ∀ (D : α → Prop) (x : UnitaryMarkChoice (unitaryMarkSlice V D)),
    unitaryMarkL1 q I (unitaryMarkSlice V (fun a ↦ ¬ D a)) c
      (unitaryDivScale q (unitaryMarkDivisor q (unitaryMarkSlice V D) x) X) ≤ η

/-- Transfer the unmarked estimate to the complementary marked measure
before imposing the collision restriction. -/
theorem unitary_mark_initial_depth_of_average (V : UnitaryMarkWindows K S α)
    (c : UnitaryLabels q) (X : ι → ℝ) {t L η : ℝ}
    (havg : ∀ Y, UnitaryMargins ℓ (ζ / 2) (exp L) Y →
      unitaryMarkAverage q I c Y (unitaryDepthTest law t) ≤ η)
    (hmargins : ∀ (D : α → Prop) (x : UnitaryMarkChoice (unitaryMarkSlice V D)),
      UnitaryMargins ℓ (ζ / 2) (exp L)
        (unitaryDivScale q (unitaryMarkDivisor q (unitaryMarkSlice V D) x) X))
    (hforget : UnitaryInitialSliceError q I V c X η) (D : α → Prop) :
    UnitaryInitialDepth q I V c X D (fun _ ↦ unitaryDepthTest law t) (η + η) := by
  intro x
  have htest (J : UnitaryTuple q) : |unitaryDepthTest law t J| ≤ 1 := by
    have h := unitary_mark_depth_range law t J
    exact (abs_of_nonneg h.1).trans_le h.2
  have herr := unitary_mark_forget_error q I (unitaryMarkSlice V (fun a ↦ ¬ D a)) c
    (unitaryDivScale q (unitaryMarkDivisor q (unitaryMarkSlice V D) x) X) _ htest
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans (herr.trans (hforget D x)))).trans
    (add_le_add_left (havg _ (hmargins D x)) η)

/-- The diagonal works on the very windows and initial scale in the
round handoff. The complementary density estimate is a separate input. -/
theorem unitary_mark_initial_diagonal (hpre : UnitaryPreliminaryDepth q I ℓ ζ law) :
    ∃ u : ℝ → ℝ, Tendsto u atTop atTop ∧ u =o[atTop] log ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ L in atTop,
        ∀ {N m : ℕ} (V : UnitaryMarkWindows K S (Fin m × α)) (s ε C : ℝ),
          UnitaryRoundBounds q I ℓ N ζ V L ε C →
          ∀ (c : UnitaryLabels q) (X : ι → ℝ), UnitaryMargins ℓ ζ (exp L) X →
            UnitaryInitialComparison q I V c X (u L) s L ε →
            UnitaryInitialSliceError q I V c X η →
            ∀ D : Fin m × α → Prop,
              unitaryMarkedMeasure q I V c X (fun z ↦
                unitaryHitTest q (unitaryMarkSlice V D) (fun a ↦ z a.val)
                  (unitaryDepthTest law (L * exp (-s) / 2))) ≤ (1 + ε) * (η + η) := by
  obtain ⟨u, hu, ho, hmass⟩ := unitary_mark_preliminary_diagonal q I ℓ ζ law hpre
  refine ⟨u, hu, ho, fun η hη ↦ ?_⟩
  filter_upwards [hmass η hη] with L hL
  intro N m V s ε C hround c X hx hcompare hforget D
  have hmargins := (hround.2.2 c X hx).2.2.2
  refine hcompare D (fun t _ ↦ unitaryDepthTest law t) (η + η)
    (add_nonneg hη.le hη.le) ?_ (fun _ _ h _ ↦ unitary_mark_depth_antitone law h)
    (unitary_mark_initial_depth_of_average q I ℓ ζ law V c X (hL c)
      (fun A ↦ (hmargins A).2.1) hforget D)
  exact fun _ J ↦ (unitary_mark_depth_range law _ J).1

end Application

section Slice

variable {ι α σ : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (hs : ∀ i, UnitaryRaySupport (q i) S)
    {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {block : α → ℕ} (g : UnitaryFixed E S N block)
    (ℓ : σ → (ι → ℝ) →L[ℝ] ℝ) {ζ : ℝ}

include hs in
private theorem initial_slice_scale {L : ℝ} (Y : ι → ℝ)
    (hy : UnitaryMargins ℓ (ζ / 2) (exp L) Y)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ∉ S)
    (v : ↥P → UnitaryPlace K) (hv : ∀ p, v p ∈ unitaryLinearPlaces K p.val)
    (hcost : (∑ p ∈ P, log (p : ℝ)) < ζ / 4 * L) :
    (fun _ : ι ↦ exp L ^ (ζ / 4)) ≤ unitaryDivScale q (unitaryPrescription q v) Y := by
  let D := unitaryPrescription q v
  have hn : (∏ j, idealNorm (D j)) = ∏ p ∈ P, (p : ℝ) := by
    simp only [idealNorm]
    rw [← Nat.cast_prod, ← Nat.cast_prod]
    exact congrArg (fun t : ℕ ↦ (t : ℝ)) (unitary_prescription_norm q hs hP v hv)
  have hD (j : ι) := one_le_idealNorm (D j)
  intro i
  have hprod : log (idealNorm (D i)) ≤ ∑ j, log (idealNorm (D j)) :=
    Finset.single_le_sum (fun j _ ↦ log_nonneg (hD j)) (Finset.mem_univ i)
  rw [← log_prod _ _ (fun j _ ↦ (zero_lt_one.trans_le (hD j)).ne'), hn,
    log_prod _ _ (fun p h ↦ (Nat.cast_pos.mpr (hP p h).1.pos).ne')] at hprod
  have hpos := zero_lt_one.trans_le (hD i)
  change exp L ^ (ζ / 4) ≤ Y i / idealNorm (D i)
  rw [le_div_iff₀ hpos]
  refine le_trans ?_ (hy.1 i).1
  rw [rpow_def_of_pos (exp_pos L), rpow_def_of_pos (exp_pos L), log_exp,
    ← exp_log hpos, ← exp_add, exp_le_exp]
  linarith [hprod.trans hcost.le]

private theorem initial_slice_cost (V : UnitaryMarkWindows K S α)
    (hn : ∀ i, (V.window i).Nonempty) {r : ℝ}
    (hcost : ∀ x y : UnitaryMarkChoice V,
      (∑ p ∈ unitaryMarkPairPrimes V x y, log (p : ℝ)) < r)
    (D : α → Prop) [DecidablePred D] (x y : UnitaryMarkChoice (unitaryMarkSlice V D)) :
    (∑ p ∈ unitaryMarkPairPrimes (unitaryMarkSlice V D) x y, log (p : ℝ)) < r := by
  let extend (z : UnitaryMarkChoice (unitaryMarkSlice V D)) : UnitaryMarkChoice V :=
    fun a ↦ if ha : D a then z ⟨a, ha⟩ else ⟨_, (hn a).choose_spec⟩
  refine lt_of_le_of_lt ?_ (hcost (extend x) (extend y))
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp' _ ↦
    log_nonneg (by exact_mod_cast (unitary_mark_pair_eligible V _ _ p hp').1.one_lt.le)
  intro p hp'
  obtain ⟨a, ha⟩ := (unitary_mem_mark_pair_primes _ _ _).mp hp'
  exact (unitary_mem_mark_pair_primes _ _ _).mpr ⟨a.val, by simpa [extend, a.property] using ha⟩

private theorem initial_slice_sum (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    (D : α → Prop) [DecidablePred D] :
    (∑ a : {a // D a}, f a.val) ≤ ∑ a, f a := by
  rw [← Finset.sum_image Subtype.val_injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ ↦ hf i)

include hs h hp hi in
/-- The full grid also supplies uniform density control on every
complementary slice at the divided scales. -/
theorem unitary_mark_initial_slice_error (hz : 0 < ζ)
    {d : ℕ} (hd : 1 + unitaryScaleBeta N / 2 < 0.9 * (1 + unitaryScaleBeta N / 2)^d)
    {m : ℝ → ℕ} {s : ℝ → ℝ} (ht : Tendsto s atTop atTop)
    (hend : ∀ᶠ L in atTop,
      s L * (1 + unitaryScaleBeta N / 2)^(m L) = (1 - unitaryScaleBeta N) * log L)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ L in atTop, ∀ V : UnitaryMarkWindows K S (Fin (m L) × α),
      V.window = (fun a ↦ unitaryFixedSlot g L
        (s L * (1 + unitaryScaleBeta N / 2)^a.1.val) a.2) →
      ∀ (c : UnitaryLabels q) (X : ι → ℝ),
        (∀ (D : Fin (m L) × α → Prop) (x : UnitaryMarkChoice (unitaryMarkSlice V D)),
          UnitaryMargins ℓ (ζ / 2) (exp L)
            (unitaryDivScale q (unitaryMarkDivisor q (unitaryMarkSlice V D) x) X)) →
        UnitaryInitialSliceError q I V c X η := by
  obtain ⟨T, δ, hδ, hT⟩ := unitary_mark_moments_uniform q I h hp hi hs hη
  have htop : Tendsto (fun L ↦ exp L ^ (ζ / 4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ζ / 4)).comp tendsto_exp_atTop
  have htop' := eventually_all.mpr fun i ↦ htop.eventually (eventually_ge_atTop (T i))
  filter_upwards [unitary_grid_slots (unitary_beta_range N).1 g.control g.lower hd ht m hend hδ,
    ht.eventually (unitary_mark_grid_loss (K := K) g (by positivity : 0 < ζ / 4)),
    htop', eventually_gt_atTop (0 : ℝ)] with L hgrid hcost hT' hL
  intro V hw c X hm D x
  have hn (i : Fin (m L) × α) : (V.window i).Nonempty := by
    rw [hw]
    exact (hgrid.1 _ i.1.isLt i.2).1
  have h₁ : (∑ a, (unitaryMarkM V a)⁻¹) < δ := by
    rw [Fintype.sum_prod_type]
    simp only [unitaryMarkM, hw]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ ∑ i, (unitaryMass (unitaryFixedSlot g L
      (s L * (1 + unitaryScaleBeta N / 2)^k) i))⁻¹) (m L)).trans_lt hgrid.2.1
  have h₂ : (∑ a, (unitaryLeast (V.window a) : ℝ)⁻¹) < δ := by
    rw [Fintype.sum_prod_type]
    simp only [hw]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ ∑ i, (unitaryLeast (unitaryFixedSlot g L
      (s L * (1 + unitaryScaleBeta N / 2)^k) i) : ℝ)⁻¹) (m L)).trans_lt hgrid.2.2.1
  let v := unitaryMarkSlice V (fun a ↦ ¬ D a)
  let Y := unitaryDivScale q (unitaryMarkDivisor q (unitaryMarkSlice V D) x) X
  have hl (y z : UnitaryMarkChoice v) :=
    initial_slice_cost V hn (hcost (m L) L hL V hw) (fun a ↦ ¬ D a) y z
  refine (hT v c Y (fun a ↦ hn a.val) ?_ ?_ ?_ ?_).2.2.2
  · exact (initial_slice_sum (fun a ↦ (unitaryMarkM V a)⁻¹)
      (fun a ↦ inv_nonneg.mpr (unitary_mark_m_pos V a (hn a)).le)
      (fun a ↦ ¬ D a)).trans_lt h₁
  · exact (initial_slice_sum (fun a ↦ (unitaryLeast (V.window a) : ℝ)⁻¹)
      (fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (fun a ↦ ¬ D a)).trans_lt h₂
  · intro y
    have hlog := hl y y
    rw [unitary_mark_diagonal_primes] at hlog
    exact le_trans hT' (initial_slice_scale q hs ℓ Y (hm D x) (unitary_mark_eligible v y)
      (unitaryMarkPlaces v y) (unitary_mark_linear v y) hlog)
  · intro y z
    exact le_trans hT' (initial_slice_scale q hs ℓ Y (hm D x) (unitary_mark_pair_eligible v y z)
      (unitaryMarkPairPlaces v y z) (unitary_mark_pair_linear v y z) (hl y z))

end Slice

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
/-- A single diagonal and its bracketed grid give the initial tail estimate
for every deletion, with the terminal mesh and round bounds on the same grid. -/
theorem unitary_mark_handoff_diagonal (ht : UnitaryChebotarev) (hz : 0 < ζ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (label : α → ι)
    (law : UnitaryDepthLaw (UnitaryTuple q)) (hpre : UnitaryPreliminaryDepth q I ℓ ζ law)
    {d : ℕ} (hd : 1 + unitaryScaleBeta N / 2 < 0.9 * (1 + unitaryScaleBeta N / 2)^d) :
    let choosePlace := unitaryMarkingChoice (E := E) B R ha hs
    ∃ u : ℝ → ℝ, Tendsto u atTop atTop ∧ u =o[atTop] log ∧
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
            UnitaryInitialComparison q I V c X (u L) (s L) L ε ∧
            ∀ D : Fin (m L) × α → Prop,
              unitaryMarkedMeasure q I V c X (fun z ↦
                unitaryHitTest q (unitaryMarkSlice V D) (fun a ↦ z a.val)
                  (unitaryDepthTest law (L * exp (-s L) / 2))) ≤ ε) ∧
          ∀ D, UnitaryFinalBox q I g ℓ mesh (unitaryMarkSlice W D) Subtype.val
            ζ L ε (Cfinal D) c₀ := by
  intro choosePlace
  obtain ⟨u, hu, ho, hdepth⟩ := unitary_mark_initial_diagonal (α := α) q I ℓ ζ law hpre
  obtain ⟨m, s, C, C₀, M, c₀, Cfinal, hc, hc₀, hm, hcontact, hcf, hs', herr, hgrid⟩ :=
    unitary_mark_handoff_bracketed (B := B) q I hs g ℓ mesh h hp hi R ha ht hz hδ hδ' label hu ho hd
  have hend := (hgrid 1 zero_lt_one).mono fun _ hL ↦ hL.2.2.2.1
  refine ⟨u, hu, ho, m, s, C, C₀, M, c₀, Cfinal, hc, hc₀, hm, hcontact, hcf, hs', herr,
    fun ε he ↦ ?_⟩
  let η := ε / (2 * (1 + ε))
  have hη : 0 < η := by dsimp [η]; positivity
  filter_upwards [hgrid ε he, hdepth η hη,
    unitary_mark_initial_slice_error q I hs h hp hi g ℓ hz hd hs' hend hη] with L hL htest hslice
  obtain ⟨hinit, hcut, hstart, hend', hcost, V, W, hv, hw, hV, hW, hcompat, hcompat',
    hround, hcompare, hfinal⟩ := hL
  refine ⟨hinit, hcut, hstart, hend', hcost, V, W, hv, hw, hV, hW, hcompat, hcompat',
    hround, fun c X hx ↦ ⟨hcompare c X hx, fun D ↦ ?_⟩, hfinal⟩
  have hf := hslice V hV c X (fun A ↦ ((hround.1.2.2 c X hx).2.2.2 A).2.1)
  refine (htest V (s L) ε C hround.1 c X hx (hcompare c X hx) hf D).trans_eq ?_
  dsimp [η]
  field_simp
  ring

section InitialUnion

variable {ι α : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ} {m : ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (V : UnitaryMarkWindows K S (Fin m × α)) (c : UnitaryLabels q) (X : ι → ℝ)

/-- A common law for the depths of all deletions of the same marked tuple.
The probability space is fixed before a deletion is chosen. -/
structure UnitaryInitialJointLaw where
  Ω : UnitaryMarkChoice V → UnitaryTuple q → Type
  support : ∀ z J, Finset (Ω z J)
  weight : ∀ z J, Ω z J → ℝ
  depth : ∀ z J, Ω z J → Finset (Fin m × α) → ℝ
  nonneg : ∀ z J y, 0 ≤ weight z J y
  total : ∀ z J, ∑ y ∈ support z J, weight z J y = 1

/-- The conditional mass of the complement of the initial good event.
Only the first d rounds enter the set of allowed deletions. -/
noncomputable def unitaryInitialBad (joint : UnitaryInitialJointLaw q V) (d : ℕ)
    (t : ℝ) (z : UnitaryMarkChoice V) (J : UnitaryTuple q) : ℝ :=
  let T := (Finset.univ.filter fun i : Fin m × α ↦ i.1.val < d).powerset
  ∑ y ∈ joint.support z J, if ∃ D ∈ T, t < joint.depth z J y D then joint.weight z J y else 0

noncomputable def unitaryInitialDepthHit (law : UnitaryDepthLaw (UnitaryTuple q))
    (t : ℝ) (D : Fin m × α → Prop) (z : UnitaryMarkChoice V) (J : UnitaryTuple q) : ℝ :=
  unitaryHitTest q (unitaryMarkSlice V D) (fun a ↦ z a.val) (unitaryDepthTest law t) J

/-- For each allowed deletion, the joint law gives the same depth tail as
the residual tuple law after removing precisely the selected marks. -/
def UnitaryInitialMarginals (joint : UnitaryInitialJointLaw q V)
    (law : UnitaryDepthLaw (UnitaryTuple q)) (d : ℕ) (t : ℝ) : Prop :=
  ∀ J ∈ (unitaryBoxes q I c X).filter (unitaryFree q), ∀ z ∈ unitaryMarkChoices q V J,
    ∀ D ∈ (Finset.univ.filter fun i : Fin m × α ↦ i.1.val < d).powerset,
      (∑ y ∈ joint.support z J, if t < joint.depth z J y D then joint.weight z J y else 0) =
        unitaryInitialDepthHit q V law t (fun i ↦ i ∈ D) z J

private theorem initial_marked_sum {β : Type} (T : Finset β)
    (G : UnitaryMarkChoice V → UnitaryTuple q → ℝ)
    (F : β → UnitaryMarkChoice V → UnitaryTuple q → ℝ)
    (hpoint : ∀ J ∈ (unitaryBoxes q I c X).filter (unitaryFree q),
      ∀ z ∈ unitaryMarkChoices q V J, G z J ≤ ∑ D ∈ T, F D z J) :
    unitaryMarkedMeasure q I V c X G ≤ ∑ D ∈ T, unitaryMarkedMeasure q I V c X (F D) := by
  unfold unitaryMarkedMeasure
  rw [← Finset.sum_div, Finset.sum_comm]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun J hJ ↦ ?_) (Nat.cast_nonneg _)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hpoint J hJ z hz) (Finset.prod_nonneg fun a _ ↦
    inv_nonneg.mpr (unitary_mark_m_pos V a ⟨(z a).val, (z a).property⟩).le)

private theorem initial_event_sum {Ω β : Type} (T : Finset β) (S : Finset Ω)
    (w : Ω → ℝ) (hw : ∀ y, 0 ≤ w y) (P : Ω → β → Prop) :
    (∑ y ∈ S, if ∃ D ∈ T, P y D then w y else 0) ≤
      ∑ D ∈ T, ∑ y ∈ S, if P y D then w y else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hn (D : β) : 0 ≤ (if P y D then w y else 0) := by
    split
    · exact hw y
    · exact le_rfl
  split
  · rename_i hbad
    obtain ⟨D, hD, hy⟩ := hbad
    exact (if_pos hy).symm.le.trans (Finset.single_le_sum (fun A _ ↦ hn A) hD)
  · exact Finset.sum_nonneg fun A _ ↦ hn A

/-- The complement of E₀ has at most the sum of the individual deletion
masses. The initial deletion count is independent of the total round count. -/
theorem unitary_mark_initial_union (joint : UnitaryInitialJointLaw q V)
    (law : UnitaryDepthLaw (UnitaryTuple q)) (d : ℕ) {t ε : ℝ} (he : 0 ≤ ε)
    (hmarg : UnitaryInitialMarginals q I V c X joint law d t)
    (htail : ∀ D : Fin m × α → Prop,
      unitaryMarkedMeasure q I V c X (fun z ↦
        unitaryHitTest q (unitaryMarkSlice V D) (fun a ↦ z a.val)
          (unitaryDepthTest law t)) ≤ ε) :
    unitaryMarkedMeasure q I V c X (unitaryInitialBad q V joint d t) ≤
      2 ^ (d * Fintype.card α) * ε := by
  let T := (Finset.univ.filter fun i : Fin m × α ↦ i.1.val < d).powerset
  let F (D : Finset (Fin m × α)) := unitaryInitialDepthHit q V law t (fun i ↦ i ∈ D)
  calc
    _ ≤ ∑ D ∈ T, unitaryMarkedMeasure q I V c X (F D) := by
      refine initial_marked_sum q I V c X T (unitaryInitialBad q V joint d t) F ?_
      intro J hJ z hz
      refine (initial_event_sum T (joint.support z J) (joint.weight z J)
        (joint.nonneg z J) (fun y D ↦ t < joint.depth z J y D)).trans ?_
      exact Finset.sum_le_sum fun D hD ↦ (hmarg J hJ z hz D hD).le
    _ ≤ ∑ _D ∈ T, ε := by
      refine Finset.sum_le_sum fun D _ ↦ ?_
      exact htail (fun i ↦ i ∈ D)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : T.card ≤ 2 ^ (d * Fintype.card α) := unitary_initial_deletion_count d
      have hc' : (T.card : ℝ) ≤ 2 ^ (d * Fintype.card α) := by exact_mod_cast hc
      exact mul_le_mul_of_nonneg_right hc' he

/-- The preliminary estimate uses half the depth scale. The bad event
at the full initial depth is contained in the bad event at half that depth. -/
theorem unitary_mark_initial_complement (joint : UnitaryInitialJointLaw q V)
    (law : UnitaryDepthLaw (UnitaryTuple q)) (d : ℕ) {L s ε : ℝ}
    (hL : 0 ≤ L) (he : 0 ≤ ε)
    (hmarg : UnitaryInitialMarginals q I V c X joint law d (L * exp (-s) / 2))
    (htail : ∀ D : Fin m × α → Prop,
      unitaryMarkedMeasure q I V c X (fun z ↦
        unitaryHitTest q (unitaryMarkSlice V D) (fun a ↦ z a.val)
          (unitaryDepthTest law (L * exp (-s) / 2))) ≤ ε) :
    unitaryMarkedMeasure q I V c X (unitaryInitialBad q V joint d (L * exp (-s))) ≤
      2 ^ (d * Fintype.card α) * ε := by
  refine le_trans ?_ (unitary_mark_initial_union q I V c X joint law d he hmarg htail)
  have hcut : L * exp (-s) / 2 ≤ L * exp (-s) :=
    half_le_self (mul_nonneg hL (exp_pos _).le)
  unfold unitaryMarkedMeasure
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun J _ ↦
    Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ ?_) (Nat.cast_nonneg _)
  · unfold unitaryInitialBad
    refine Finset.sum_le_sum fun y _ ↦ ?_
    split
    · rename_i hbad
      obtain ⟨D, hD, hy⟩ := hbad
      rw [if_pos ⟨D, hD, hcut.trans_lt hy⟩]
    · split
      · exact joint.nonneg z J y
      · exact le_rfl
  · exact Finset.prod_nonneg fun a _ ↦
      inv_nonneg.mpr (unitary_mark_m_pos V a ⟨(z a).val, (z a).property⟩).le

end InitialUnion

end Manin
