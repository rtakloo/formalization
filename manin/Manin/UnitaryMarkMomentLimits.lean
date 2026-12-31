import Manin.UnitaryMarkFixed
import Manin.UnitaryMargins
import Manin.UnitaryMarked

/-! Lemma 19.2 and §33. Uniform moment bounds for growing disjoint
windows. The fixed grid supplies the two reciprocal sums and preserves
the scale margins after every pair of marked selections. -/

namespace Manin
open NumberField Filter Topology Real
open scoped Classical nonZeroDivisors

variable {ι α : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (w : UnitaryMarkWindows K S α) (c : UnitaryLabels q) (X : ι → ℝ)

private theorem sum_pair_bound (x y : UnitaryMarkChoice w) (f : ℕ → ℝ)
    (hf : ∀ p, 0 ≤ f p) :
    (∑ p ∈ unitaryMarkPairPrimes w x y, f p) ≤
      ∑ a, (f (x a).val + f (y a).val) := by
  rw [unitaryMarkPairPrimes, Finset.sum_biUnion]
  · refine Finset.sum_le_sum fun a _ ↦ ?_
    by_cases h : (x a).val = (y a).val
    · rw [h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton]
      exact le_add_of_nonneg_right (hf _)
    · rw [Finset.sum_insert (by simpa using h), Finset.sum_singleton]
  · intro a _ b _ h
    exact (w.separate a b h).mono
      (by simp [Finset.insert_subset_iff, (x a).property, (y a).property])
      (by simp [Finset.insert_subset_iff, (x b).property, (y b).property])

/-- For either selection, the reciprocal cost is at most the sum over
least primes. A pair pays at most twice that sum. -/
theorem unitary_mark_pair_mass (hw : ∀ a, (w.window a).Nonempty)
    (x y : UnitaryMarkChoice w) :
    unitaryMass (unitaryMarkPairPrimes w x y) ≤
      2 * ∑ a, (unitaryLeast (w.window a) : ℝ)⁻¹ := by
  apply (sum_pair_bound w x y (fun p ↦ (p : ℝ)⁻¹)
    (fun p ↦ inv_nonneg.mpr (Nat.cast_nonneg p))).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h (p : ↥(w.window a)) : (p.val : ℝ)⁻¹ ≤ (unitaryLeast (w.window a) : ℝ)⁻¹ := by
    rw [unitaryLeast, dif_pos (hw a)]
    exact inv_anti₀ (Nat.cast_pos.mpr (w.eligible a _ (Finset.min'_mem _ _)).1.pos)
      (Nat.cast_le.mpr (Finset.min'_le _ _ p.property))
  rw [two_mul]
  exact add_le_add (h (x a)) (h (y a))

theorem unitary_mark_diagonal_primes (x : UnitaryMarkChoice w) :
    unitaryMarkPairPrimes w x x = unitaryMarkPrimes w x := by
  ext p
  simp [unitary_mem_mark_pair_primes, unitary_mem_mark_primes, eq_comm]

/-- The mean absolute deviation is controlled by the centered second
moment, with the actual population as denominator. -/
theorem unitary_mark_L1_sq (hn : 0 < unitaryPopulation q I (unitaryFree q) c X) :
    unitaryMarkL1 q I w c X ^ 2 ≤
      unitaryMarkMoment w q I c X 2 - 2 * unitaryMarkMoment w q I c X 1 + 1 := by
  let A := (unitaryBoxes q I c X).filter (unitaryFree q)
  let f := unitaryMarkDensity w q
  have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun J ↦ |f J - 1|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
  have he : (∑ J ∈ A, (f J - 1)^2) =
      (∑ J ∈ A, f J ^ 2) - 2 * (∑ J ∈ A, f J) + A.card := by
    simp_rw [sub_sq, mul_one, one_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [he] at h
  change 0 < (A.card : ℝ) at hn
  change ((∑ J ∈ A, |f J - 1|) / A.card)^2 ≤
    (∑ J ∈ A, f J ^ 2) / A.card - 2 * ((∑ J ∈ A, f J ^ 1) / A.card) + 1
  simp only [pow_one]
  rw [div_pow, div_le_iff₀ (pow_pos hn 2)]
  convert h using 1
  field_simp
  ring

variable {a b : ι → ℝ}
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))
    (hs : ∀ i, UnitaryRaySupport (q i) S)

include h hp hi hs in
/-- Uniformity in the prime set, all labeled places, classes and scales
in (19.3), obtained from the varying-prescription theorem. -/
theorem unitary_mark_weight_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ (T : ι → ℝ) (δ : ℝ), 0 < δ ∧
      ∀ (P : Finset ℕ) (_hP : ∀ p ∈ P, p.Prime ∧ p ∉ S)
        (v : ↥P → UnitaryPlace K) (_hv : ∀ p, v p ∈ unitaryLinearPlaces K p.val)
        (c : UnitaryLabels q) (X : ι → ℝ),
        T ≤ unitaryDivScale q (unitaryPrescription q v) X → unitaryMass P < δ →
        |unitaryWeight q I (fun J ↦ ∀ p, unitaryHits q (v p) J) c X /
          (∏ p ∈ P, (p : ℝ)⁻¹) - 1| < ε := by
  let β := (Σ P : Finset ℕ, {v : ↥P → UnitaryPlace K //
    (∀ p ∈ P, p.Prime ∧ p ∉ S) ∧ ∀ p, v p ∈ unitaryLinearPlaces K p.val}) ×
      UnitaryLabels q × (ι → ℝ)
  let Y := fun z : β ↦ (unitaryDivScale q (unitaryPrescription q z.1.2.val) z.2.2,
    unitaryMass z.1.1)
  let l := comap Y (atTop ×ˢ 𝓝 0)
  have ht : Tendsto Y l (atTop ×ˢ 𝓝 0) := tendsto_comap
  have hu := unitary_div_weights q I h hp hi hs (fun z : β ↦ z.1.1)
    (fun z ↦ z.1.2.property.1) (fun z ↦ z.1.2.val) (fun z ↦ z.1.2.property.2)
    (fun z ↦ z.2.1) (fun z ↦ z.2.2) ht.fst ht.snd
  obtain ⟨u, hu', v, hv', huv⟩ := eventually_prod_iff.mp
    (eventually_comap.mp (Metric.tendsto_nhds.mp hu ε he))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hu'
  obtain ⟨δ, hd, hδ⟩ := Metric.eventually_nhds_iff.mp hv'
  refine ⟨T, δ, hd, fun P hP V hV c X hx hr ↦ ?_⟩
  have hm : 0 ≤ unitaryMass P := Finset.sum_nonneg fun p _ ↦ inv_nonneg.mpr (Nat.cast_nonneg p)
  have hv'' := hδ (y := unitaryMass P) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hm])
  have hres := huv (hT _ hx) hv'' (⟨P, ⟨V, hP, hV⟩⟩, c, X) rfl
  rw [Real.dist_eq] at hres
  exact hres

private theorem first_bound (hw : ∀ a, (w.window a).Nonempty) {ε : ℝ}
    (he : ∀ x : UnitaryMarkChoice w,
      |unitaryWeight q I (fun J ↦ ∀ p, unitaryHits q (unitaryMarkPlaces w x p) J) c X /
        (∏ p ∈ unitaryMarkPrimes w x, (p : ℝ)⁻¹) - 1| < ε) :
    |unitaryMarkMoment w q I c X 1 - 1| ≤ ε := by
  have hw' : 0 ≤ unitaryMarkWeight w :=
    Finset.prod_nonneg fun a _ ↦ (inv_pos.mpr (unitary_mark_m_pos w a (hw a))).le
  rw [unitary_mark_first_moment, ← unitary_mark_first_reciprocal w hw, ← mul_sub,
    abs_mul, abs_of_nonneg hw', ← Finset.sum_sub_distrib]
  calc
    _ ≤ unitaryMarkWeight w * (∑ x : UnitaryMarkChoice w,
        ε * ∏ p ∈ unitaryMarkPrimes w x, (p : ℝ)⁻¹) := by
      apply mul_le_mul_of_nonneg_left _ hw'
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
      have hr : 0 < ∏ p ∈ unitaryMarkPrimes w x, (p : ℝ)⁻¹ :=
        Finset.prod_pos fun p h ↦ inv_pos.mpr (Nat.cast_pos.mpr
          (unitary_mark_eligible w x p h).1.pos)
      have hx := he x
      rw [div_sub_one hr.ne', abs_div, abs_of_pos hr, div_lt_iff₀ hr] at hx
      exact hx.le
    _ = ε := by
      rw [← Finset.mul_sum, mul_left_comm, unitary_mark_first_reciprocal w hw, mul_one]

private theorem second_bound (hw : ∀ a, (w.window a).Nonempty) {ε : ℝ} (he : 0 < ε)
    (hr : ∀ x y : UnitaryMarkChoice w,
      |unitaryWeight q I (fun J ↦ ∀ p, unitaryHits q (unitaryMarkPairPlaces w x y p) J) c X /
        (∏ p ∈ unitaryMarkPairPrimes w x y, (p : ℝ)⁻¹) - 1| < ε) :
    unitaryMarkMoment w q I c X 2 ≤ (1 + ε) * ∏ a, (1 + (unitaryMarkM w a)⁻¹) := by
  rw [unitary_mark_second_moment]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (unitary_mark_second_reciprocal w hw)
    (by positivity))
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  have ht : 0 < ∏ p ∈ unitaryMarkPairPrimes w x y, (p : ℝ)⁻¹ :=
    Finset.prod_pos fun p h ↦ inv_pos.mpr (Nat.cast_pos.mpr
      (unitary_mark_pair_eligible w x y p h).1.pos)
  rw [← div_le_iff₀ ht]
  linarith only [(abs_lt.mp (hr x y)).2]

/-- The error bounds are simultaneous in the number of windows, the
class and the scale. The second moment keeps its diagonal correction. -/
def UnitaryMarkMomentBounds (ε : ℝ) : Prop :=
  |unitaryMarkMoment w q I c X 1 - 1| ≤ ε ∧
  unitaryMarkMoment w q I c X 2 ≤ (1 + ε) * ∏ a, (1 + (unitaryMarkM w a)⁻¹) ∧
  unitaryMarkMoment w q I c X 2 ≤ 1 + ε ∧
  unitaryMarkL1 q I w c X ≤ ε

include h hp hi hs in
theorem unitary_mark_moments_uniform {ε : ℝ} (he : 0 < ε) :
    ∃ (T : ι → ℝ) (δ : ℝ), 0 < δ ∧
      ∀ {α : Type} [Fintype α] (w : UnitaryMarkWindows K S α)
        (c : UnitaryLabels q) (X : ι → ℝ), (∀ a, (w.window a).Nonempty) →
        (∑ a, (unitaryMarkM w a)⁻¹) < δ →
        (∑ a, (unitaryLeast (w.window a) : ℝ)⁻¹) < δ →
        (∀ x : UnitaryMarkChoice w, T ≤ unitaryDivScale q (unitaryMarkDivisor q w x) X) →
        (∀ x y : UnitaryMarkChoice w, T ≤ unitaryDivScale q
          (unitaryPrescription q (unitaryMarkPairPlaces w x y)) X) →
        UnitaryMarkMomentBounds q I w c X ε := by
  let η := min ε (ε^2 / 3)
  have hη : 0 < η := by dsimp [η]; positivity
  have ht : Tendsto (fun t : ℝ ↦ (1 + t) * exp t) (𝓝 0) (𝓝 1) := by
    have h₀ : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0) := tendsto_id
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.add h₀).mul h₀.rexp
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually (gt_mem_nhds (lt_add_of_pos_right 1 hη)))
  let d := min η (r / 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have he' : (1 + d) * exp d < 1 + η := hr' (y := d) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hd]
    exact (min_le_right _ _).trans_lt (half_lt_self hr))
  obtain ⟨T, δ, hδ, hT⟩ := unitary_mark_weight_uniform q I h hp hi hs hd
  obtain ⟨U, hU⟩ := eventually_atTop.mp (unitary_scalar_lower q I h hp hi hs)
  refine ⟨T ⊔ U ⊔ (fun _ ↦ 1), min d (δ / 2), by positivity, ?_⟩
  intro α _ w c X hw hm hl hx hy
  have hX : T ⊔ U ⊔ (fun _ ↦ 1) ≤ X := by
    let x : UnitaryMarkChoice w := fun a ↦ ⟨_, (hw a).choose_spec⟩
    intro i
    have h₁ := hx x i
    have h₂ := one_le_idealNorm (unitaryMarkDivisor q w x i)
    have h₃ : 1 ≤ unitaryDivScale q (unitaryMarkDivisor q w x) X i :=
      (le_sup_right : (fun _ : ι ↦ (1 : ℝ)) ≤ _).trans (hx x) i
    exact h₁.trans ((le_mul_of_one_le_right (zero_le_one.trans h₃) h₂).trans_eq
      (div_mul_cancel₀ _ (zero_lt_one.trans_le h₂).ne'))
  have hU' : U ≤ X := (le_sup_right.trans le_sup_left).trans hX
  have hV := unitary_volume_pos (X := X) fun i ↦
    zero_lt_one.trans_le ((le_sup_right.trans hX) i)
  have hn := (mul_pos (half_pos (unitary_scalar_pos q I hp hi S)) hV).trans (hU _ hU' c)
  have hT' : T ≤ T ⊔ U ⊔ (fun _ ↦ 1) := le_sup_left.trans le_sup_left
  have hmass (x y : UnitaryMarkChoice w) : unitaryMass (unitaryMarkPairPrimes w x y) < δ :=
    (unitary_mark_pair_mass w hw x y).trans_lt (by linarith [(lt_min_iff.mp hl).2])
  have h₁ := first_bound q I w c X hw (ε := d) fun x ↦
    hT _ (unitary_mark_eligible w x) _ (unitary_mark_linear w x) c X
      (hT'.trans (hx x)) (by rw [← unitary_mark_diagonal_primes]; exact hmass x x)
  have h₂ := second_bound q I w c X hw hd fun x y ↦
    hT _ (unitary_mark_pair_eligible w x y) _ (unitary_mark_pair_linear w x y) c X
      (hT'.trans (hy x y)) (hmass x y)
  have hdη : d ≤ η := min_le_left _ _
  have hηε : η ≤ ε := min_le_left _ _
  have hprod : (∏ a, (1 + (unitaryMarkM w a)⁻¹)) ≤ exp d := by
    apply le_trans _ (exp_le_exp.mpr (lt_min_iff.mp hm).1.le)
    rw [exp_sum]
    exact Finset.prod_le_prod (fun a _ ↦ add_nonneg zero_le_one
      (inv_nonneg.mpr (unitary_mark_m_pos w a (hw a)).le))
      (fun a _ ↦ by rw [add_comm]; exact add_one_le_exp _)
  have h₂' := h₂.trans ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans he'.le)
  refine ⟨h₁.trans (hdη.trans hηε), h₂.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (hdη.trans hηε) _) (Finset.prod_nonneg fun a _ ↦
      add_nonneg zero_le_one (inv_nonneg.mpr (unitary_mark_m_pos w a (hw a)).le))),
    h₂'.trans (add_le_add_left hηε _), ?_⟩
  have hsq := unitary_mark_L1_sq q I w c X hn
  have hη' : η ≤ ε^2 / 3 := min_le_right _ _
  nlinarith only [hsq, h₂', (abs_le.mp h₁).1, hdη, hη', he]

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {block : α → ℕ} (g : UnitaryFixed E S N block)

include hs in
private theorem divisor_log_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ∉ S)
    (v : ↥P → UnitaryPlace K) (hv : ∀ p, v p ∈ unitaryLinearPlaces K p.val) (i : ι) :
    log (idealNorm (unitaryPrescription q v i)) ≤ ∑ p ∈ P, log (p : ℝ) := by
  let D := unitaryPrescription q v
  have hn : (∏ j, idealNorm (D j)) = ∏ p ∈ P, (p : ℝ) := by
    simp only [idealNorm]
    rw [← Nat.cast_prod, ← Nat.cast_prod]
    exact congrArg (fun t : ℕ ↦ (t : ℝ)) (unitary_prescription_norm q hs hP v hv)
  have hD (j : ι) := one_le_idealNorm (D j)
  have hprod : log (idealNorm (D i)) ≤ ∑ j, log (idealNorm (D j)) :=
    Finset.single_le_sum (fun j _ ↦ log_nonneg (hD j)) (Finset.mem_univ i)
  apply hprod.trans_eq
  rw [← log_prod _ _ (fun j _ ↦ (zero_lt_one.trans_le (hD j)).ne'), hn,
    log_prod _ _ (fun p h ↦ (Nat.cast_pos.mpr (hP p h).1.pos).ne')]

/-- Every selected pair has negligible logarithmic cost. The diagonal
case includes the cost of a single list. -/
theorem unitary_mark_grid_loss {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℕ) (L : ℝ), 0 < L →
      ∀ W : UnitaryMarkWindows K S (Fin m × α),
        W.window = (fun a ↦ unitaryFixedSlot g L
          (s * (1 + unitaryScaleBeta N / 2)^a.1.val) a.2) →
        ∀ x y : UnitaryMarkChoice W,
          (∑ p ∈ unitaryMarkPairPrimes W x y, log (p : ℝ)) < ε * L := by
  have hr : 1 < 1 + unitaryScaleBeta N / 2 :=
    lt_add_of_pos_right _ (half_pos (unitary_beta_range N).1)
  filter_upwards [unitary_slot_loss hr he (unitarySplit E \ (S : Set ℕ))
    g.a g.b g.lower] with s hl
  intro m L hL W hw x y
  let p (k : ℕ) (i : α) (d : Fin 2) : ℕ :=
    if hk : k < m then
      if d = 0 then (x (⟨k,hk⟩, i)).val else (y (⟨k,hk⟩, i)).val
    else 1
  have hp (k : ℕ) (hk : k < m) (i : α) (d : Fin 2) :
      p k i d ∈ unitaryFixedSlot g L (s * (1 + unitaryScaleBeta N / 2)^k) i := by
    have h := congrFun hw (⟨k,hk⟩, i)
    rw [← h]
    simp only [p, dif_pos hk]
    split
    · exact (x _).property
    · exact (y _).property
  have hs := hl m L hL p hp
  have hsum : (∑ a, (log ((x a).val : ℝ) + log ((y a).val : ℝ))) =
      ∑ k ∈ Finset.range m, ∑ i, ∑ d, log (p k i d : ℝ) := by
    rw [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Fin.sum_univ_two, p, k.isLt]
  apply lt_of_le_of_lt _ hs
  rw [← hsum]
  refine (Finset.sum_le_sum (s := unitaryMarkPairPrimes W x y)
    (fun p _ ↦ le_max_left (log (p : ℝ)) 0)).trans ?_
  refine (sum_pair_bound W x y (fun p ↦ max (log (p : ℝ)) 0)
    (fun _ ↦ le_max_right _ _)).trans ?_
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h (t : ↥(W.window a)) : 0 ≤ log (t.val : ℝ) :=
    log_nonneg (by exact_mod_cast (W.eligible a _ t.property).1.one_lt.le)
  rw [max_eq_left (h (x a)), max_eq_left (h (y a))]

include hs in
private theorem prescription_margins {κ : Type} [Fintype κ]
    (ℓ : κ → (ι → ℝ) →L[ℝ] ℝ) {ζ η B : ℝ} (hB : 1 < B) (X : ι → ℝ)
    (hx : UnitaryMargins ℓ ζ B X)
    (hm : ∀ (B : ℝ) (X D : ι → ℝ), 1 < B → UnitaryMargins ℓ ζ B X →
      (∀ i, 1 ≤ D i ∧ log (D i) ≤ η * log B) →
      UnitaryMargins ℓ (ζ / 2) B (fun i ↦ X i / D i))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ∉ S)
    (v : ↥P → UnitaryPlace K) (hv : ∀ p, v p ∈ unitaryLinearPlaces K p.val)
    (hlog : (∑ p ∈ P, log (p : ℝ)) < η * log B) :
    UnitaryMargins ℓ (ζ / 2) B (unitaryDivScale q (unitaryPrescription q v) X) := by
  exact hm B X (fun i ↦ idealNorm (unitaryPrescription q v i)) hB hx fun i ↦
    ⟨one_le_idealNorm _, (divisor_log_bound q hs hP v hv i).trans hlog.le⟩

include hs in
/-- Use the exact divisor at each label, including repeated labels.
Both the upper and lower scale bounds and every fixed slope survive. -/
theorem unitary_mark_grid_margins {κ : Type} [Fintype κ]
    (ℓ : κ → (ι → ℝ) →L[ℝ] ℝ) {ζ : ℝ} (hz : 0 < ζ) :
    ∀ᶠ s : ℝ in atTop, ∀ (m : ℕ) (B : ℝ) (X : ι → ℝ), 1 < B →
      UnitaryMargins ℓ ζ B X → ∀ W : UnitaryMarkWindows K S (Fin m × α),
        W.window = (fun a ↦ unitaryFixedSlot g (log B)
          (s * (1 + unitaryScaleBeta N / 2)^a.1.val) a.2) →
        (∀ x : UnitaryMarkChoice W, UnitaryMargins ℓ (ζ / 2) B
          (unitaryDivScale q (unitaryMarkDivisor q W x) X)) ∧
        (∀ x y : UnitaryMarkChoice W, UnitaryMargins ℓ (ζ / 2) B
          (unitaryDivScale q (unitaryPrescription q (unitaryMarkPairPlaces W x y)) X)) := by
  obtain ⟨η, hη, hη'⟩ := unitary_margin_loss ℓ hz
  filter_upwards [unitary_mark_grid_loss (K := K) g hη] with s hl
  intro m B X hB hx W hw
  constructor
  · intro x
    have hlog := hl m (log B) (log_pos hB) W hw x x
    rw [unitary_mark_diagonal_primes] at hlog
    unfold unitaryMarkDivisor
    exact prescription_margins q hs ℓ hB X hx hη' (unitaryMarkPrimes W x) (unitary_mark_eligible W x) (unitaryMarkPlaces W x)
      (unitary_mark_linear W x) hlog
  · intro x y
    exact prescription_margins q hs ℓ hB X hx hη' (unitaryMarkPairPrimes W x y) (unitary_mark_pair_eligible W x y)
      (unitaryMarkPairPlaces W x y) (unitary_mark_pair_linear W x y)
      (hl m (log B) (log_pos hB) W hw x y)

include h hp hi hs in
/-- A single grid works for each error tolerance, every admissible
scale vector, every class and every coherent choice of labeled places. -/
theorem unitary_mark_grid_limits {κ : Type} [Fintype κ]
    (ℓ : κ → (ι → ℝ) →L[ℝ] ℝ) {ζ : ℝ} (hz : 0 < ζ)
    {u : ℝ → ℝ} (hu : Tendsto u atTop atTop) (ho : u =o[atTop] log)
    {d : ℕ} (hd : 1 + unitaryScaleBeta N / 2 < 0.9 * (1 + unitaryScaleBeta N / 2)^d) :
    ∃ (m : ℝ → ℕ) (s : ℝ → ℝ), Tendsto s atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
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
  refine ⟨hL.1.2.2.1, fun W hw ↦ ?_⟩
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

include h hp hi hs in
/-- The growing-list statement of Lemma 19.2 for a general parameter
filter. Proximity to one holds uniformly over all classes and tests. -/
theorem unitary_mark_moments_limit {β : Type} {l : Filter β} {κ : β → Type}
    [∀ z, Fintype (κ z)] (W : ∀ z, UnitaryMarkWindows K S (κ z)) (Y : β → ι → ℝ)
    (hw : ∀ᶠ z in l, ∀ a, ((W z).window a).Nonempty)
    (hm : Tendsto (fun z ↦ ∑ a, (unitaryMarkM (W z) a)⁻¹) l (𝓝 0))
    (hr : Tendsto (fun z ↦ ∑ a, (unitaryLeast ((W z).window a) : ℝ)⁻¹) l (𝓝 0))
    (hx : ∀ T : ι → ℝ, ∀ᶠ z in l, ∀ x : UnitaryMarkChoice (W z),
      T ≤ unitaryDivScale q (unitaryMarkDivisor q (W z) x) (Y z))
    (hy : ∀ T : ι → ℝ, ∀ᶠ z in l, ∀ x y : UnitaryMarkChoice (W z),
      T ≤ unitaryDivScale q (unitaryPrescription q (unitaryMarkPairPlaces (W z) x y)) (Y z)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ z in l, ∀ c : UnitaryLabels q,
      UnitaryMarkMomentBounds q I (W z) c (Y z) ε ∧
      ∀ F : UnitaryTuple q → ℝ, (∀ J, |F J| ≤ 1) →
        |unitaryMarkedMeasure q I (W z) c (Y z) (fun _ ↦ F) -
          unitaryMarkAverage q I c (Y z) F| ≤ ε := by
  intro ε he
  obtain ⟨T, δ, hd, hT⟩ := unitary_mark_moments_uniform q I h hp hi hs he
  filter_upwards [hw, hm.eventually (gt_mem_nhds hd), hr.eventually (gt_mem_nhds hd),
    hx T, hy T] with z hw' hm' hr' hx' hy'
  intro c
  have hbound := hT (W z) c (Y z) hw' hm' hr' hx' hy'
  exact ⟨hbound, fun F hF ↦
    (unitary_mark_forget_error q I (W z) c (Y z) F hF).trans hbound.2.2.2⟩

include h hp hi hs in
/-- For fixed windows the two reciprocal sums follow from divergence
of the least primes and the full masses. Apply the moment theorem
directly to the scales and classes after the prior divisions. -/
theorem unitary_mark_fixed_moments {β : Type} {l : Filter β}
    (W : β → UnitaryMarkWindows K S α) (A : β → UnitaryTuple q)
    (C : β → UnitaryLabels q) (Y : β → ι → ℝ)
    (hw : ∀ᶠ z in l, ∀ a, ((W z).window a).Nonempty)
    (hm : ∀ a, Tendsto (fun z ↦ unitaryMarkM (W z) a) l atTop)
    (hr : ∀ a, Tendsto (fun z ↦ (unitaryLeast ((W z).window a) : ℝ)) l atTop)
    (hx : ∀ T : ι → ℝ, ∀ᶠ z in l, ∀ x : UnitaryMarkChoice (W z),
      T ≤ unitaryDivScale q (unitaryMarkDivisor q (W z) x) (unitaryDivScale q (A z) (Y z)))
    (hy : ∀ T : ι → ℝ, ∀ᶠ z in l, ∀ x y : UnitaryMarkChoice (W z),
      T ≤ unitaryDivScale q (unitaryPrescription q (unitaryMarkPairPlaces (W z) x y))
        (unitaryDivScale q (A z) (Y z))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ z in l, ∀ F : UnitaryTuple q → ℝ, (∀ J, |F J| ≤ 1) →
      |unitaryMarkAverage q I (unitaryDivClass q (A z) (C z)) (unitaryDivScale q (A z) (Y z)) F -
        unitaryMarkLaw q I (W z) (A z) (C z) (Y z) (fun _ ↦ F)| ≤ ε := by
  have hm' : Tendsto (fun z ↦ ∑ a, (unitaryMarkM (W z) a)⁻¹) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ (fun a _ ↦ (hm a).inv_tendsto_atTop)
  have hr' : Tendsto (fun z ↦ ∑ a, (unitaryLeast ((W z).window a) : ℝ)⁻¹) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ (fun a _ ↦ (hr a).inv_tendsto_atTop)
  refine unitary_mark_fixed_limit q I hs h hp hi W A C Y hw hx
    (Metric.tendsto_nhds.mpr fun ε he ↦ ?_)
  filter_upwards [unitary_mark_moments_limit q I h hp hi hs W
    (fun z ↦ unitaryDivScale q (A z) (Y z)) hw hm' hr' hx hy (ε / 2) (half_pos he)]
    with z hz
  have hn : 0 ≤ unitaryMarkL1 q I (W z) (unitaryDivClass q (A z) (C z))
      (unitaryDivScale q (A z) (Y z)) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact (hz _).1.2.2.2.trans_lt (half_lt_self he)

end Manin
