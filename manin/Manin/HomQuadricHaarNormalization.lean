import Manin.HomRestrictedMetricJacobian
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.RingTheory.DedekindDomain.Different

/-! The specified measure ν and equation (13.5) for T\SL₂ over a number field.

`HomRestrictedMetricJacobian` constructs a restricted product of metric measures, normalized by mass
one on integral points at almost all places. Here the measure is the one of TeX 1205–1211,
ν = ρ ∏_v λ_v⁻¹ dω_{H,v}, formed with the self-dual measures of TeX 1159–1168.

* `hom_qhn_local`: at one place dg_v = exp(h_z) dν_v d^×t with constant one, over every local field;
* `hom_qhn_local_masses`: the masses of the integral points at a nonarchimedean place;
* `hom_qhn_exists`, `hom_qhn_unique`: restricted products with a convergent product of masses;
* `hom_qhn_specified`, `hom_qhn_compare`: the specified measures, and ν as an explicit multiple of
  the measures of `HomRestrictedMetricJacobian`;
* `hom_qhn_right_haar`, `hom_qhn_normalized`: equation (13.5), and `HomRhdNormalized` on an explicit
  set;
* `hom_qhn_mass`: the mass of T(F)\T(𝔸)¹ occurs once;
* `hom_qhn_number_field`, `hom_qhn_rational`: the statement over F, where the residue ρ of ζ_F is a
  hypothesis, and over ℚ, where ρ = 1 is proved.

The theorems state right invariance, σ-finiteness and, where it is used, that a measure is not zero.
The names with "Haar" mean this. Regularity and finiteness on compact sets are not stated for the
measures on SL₂(K), SL₂(𝔸), T(𝔸) and T(𝔸)¹.

The period model, Proposition 13.1 and the Tamagawa numbers of T and SL₂ are not treated. -/

namespace Manin

open Filter MeasureTheory Set
open scoped ENNReal NNReal

/-! ### One place: the masses, the torus and the group -/

section Local

open Matrix MulOpposite
open scoped RightActions

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K]

/-- The absolute value is nonarchimedean. -/
def HomQhnUltra (K : Type*) [NontriviallyNormedField K] [ProperSpace K] : Prop :=
  ∀ x y : K, homLmjAbs (x + y) ≤ max (homLmjAbs x) (homLmjAbs y)

/-- The larger of two values survives in a difference. -/
theorem hom_qhn_sub (hu : HomQhnUltra K) {x y : K} (h : homLmjAbs x < homLmjAbs y) :
    homLmjAbs (x - y) = homLmjAbs y ∧ homLmjAbs (y - x) = homLmjAbs y := by
  have hn := hom_ohc_abs_neg (hom_lmj_abs_nonneg (K := K))
  have h1 : homLmjAbs (y - x) = homLmjAbs y := by
    refine le_antisymm ?_ ?_
    · have := hu y (-x)
      rw [hn, ← sub_eq_add_neg, max_eq_left h.le] at this
      exact this
    · by_contra! h2
      have h3 := hu (y - x) x
      rw [sub_add_cancel] at h3
      exact h3.not_lt (max_lt h2 h)
  exact ⟨by rw [← hn, neg_sub, h1], h1⟩

/-- The integral points of the quadric, in the coordinates (u, w). -/
theorem hom_qhn_integral_chart {p : K × K} (h : p.1 ≠ p.2) :
    HomOhcIntegral homLmjAbs (homRmjChart p).1 ↔
      homLmjMax (p.1, 1) * homLmjMax (p.2, 1) ≤ homLmjAbs (p.1 - p.2) := by
  have h1 := hom_lmj_abs_pos (sub_ne_zero.mpr h)
  have h2 : HomOhcIntegral homLmjAbs (homRmjChart p).1 ↔ homRmjMax (homRmjChart p) ≤ 1 := by
    constructor
    · intro h3
      exact max_le (max_le (h3 0 0) (h3 0 1)) (max_le (h3 1 0) (h3 1 1))
    · exact fun h3 i j => (hom_ohc_entry_le _ i j).trans h3
  rw [h2, hom_rmj_max_chart h, map_inv₀, ← div_eq_mul_inv, div_le_one h1]

variable [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]

/-- The volume of the integers |x| ≤ 1. -/
noncomputable def homQhnVol : ℝ≥0∞ := μ {x | homLmjAbs x ≤ 1}

/-- The volume of the open unit ball |x| < 1, the maximal ideal. -/
noncomputable def homQhnVolMax : ℝ≥0∞ := μ {x | homLmjAbs x < 1}

omit [BorelSpace K] [μ.IsAddHaarMeasure] in
theorem hom_qhn_vol_ball : homQhnVol μ = μ (Metric.closedBall 0 1) := by
  unfold homQhnVol
  congr 1
  ext x
  simp [hom_lmj_abs_le_one]

omit [BorelSpace K] in
theorem hom_qhn_vol_ne : homQhnVol μ ≠ 0 ∧ homQhnVol μ ≠ ∞ := by
  rw [hom_qhn_vol_ball]
  exact ⟨(Metric.measure_closedBall_pos μ _ one_pos).ne', measure_closedBall_lt_top.ne⟩

theorem hom_qhn_le_measurable : MeasurableSet {x : K | homLmjAbs x ≤ 1} :=
  measurableSet_le hom_lmj_abs_measurable measurable_const

theorem hom_qhn_lt_measurable : MeasurableSet {x : K | homLmjAbs x < 1} :=
  measurableSet_lt hom_lmj_abs_measurable measurable_const

/-- The inversion u ↦ −1/u. -/
theorem hom_qhn_invert {f : K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, ENNReal.ofReal (homLmjAbs (u ^ 2)⁻¹) * f (-u⁻¹) ∂μ = ∫⁻ u, f u ∂μ := by
  have h1 := hom_lmj_moebius μ (a := (0 : K)) (b := 1) (c := -1) (d := 0) (by ring) f hf
  simp only [mul_one, add_zero, mul_zero, zero_add, neg_div, one_div] at h1
  rw [← h1]
  refine (setLIntegral_eq_of_support_subset ?_).symm
  intro u hu h
  have h2 : u = 0 := by simpa using h
  simp [h2] at hu

/-- The part |u| > 1 of the metric measure of the line is as large as the maximal ideal. -/
theorem hom_qhn_outer :
    ∫⁻ u in {u | homLmjAbs u ≤ 1}ᶜ, ENNReal.ofReal ((homLmjMax (u, 1) ^ 2)⁻¹) ∂μ =
      homQhnVolMax μ := by
  have h1 := hom_qhn_invert μ (measurable_one.indicator (hom_qhn_lt_measurable (K := K)))
  rw [lintegral_indicator_one hom_qhn_lt_measurable] at h1
  rw [homQhnVolMax, ← h1, ← lintegral_indicator hom_qhn_le_measurable.compl]
  refine lintegral_congr fun u => ?_
  have hn := hom_ohc_abs_neg (hom_lmj_abs_nonneg (K := K))
  by_cases h : homLmjAbs u ≤ 1
  · rw [indicator_of_not_mem (by simpa using h)]
    by_cases h0 : u = 0
    · simp [h0]
    rw [indicator_of_not_mem, mul_zero]
    simp only [mem_setOf_eq, hn, map_inv₀, not_lt]
    exact (one_le_inv₀ (hom_lmj_abs_pos h0)).mpr h
  · have h2 := not_le.mp h
    rw [indicator_of_mem (by simpa using h2), indicator_of_mem]
    · simp [homLmjMax, h2.le]
    · simp only [mem_setOf_eq, hn, map_inv₀]
      exact inv_lt_one_of_one_lt₀ h2

omit [μ.IsAddHaarMeasure] in
theorem hom_qhn_inner_one :
    ∫⁻ u in {u | homLmjAbs u ≤ 1}, ENNReal.ofReal ((homLmjMax (u, 1) ^ 2)⁻¹) ∂μ =
      homQhnVol μ := by
  rw [setLIntegral_congr_fun hom_qhn_le_measurable (g := fun _ => 1)
    (Eventually.of_forall fun u hu => ?_), setLIntegral_one, homQhnVol]
  have h : homLmjAbs u ≤ 1 := hu
  simp [homLmjMax, h]

/-- **The mass of the projective line**: vol(𝒪) + vol(𝔪), over every local field. -/
theorem hom_qhn_line_mass : ∫⁻ u, ENNReal.ofReal ((homLmjMax (u, 1) ^ 2)⁻¹) ∂μ =
    homQhnVol μ + homQhnVolMax μ := by
  rw [← lintegral_add_compl _ hom_qhn_le_measurable, hom_qhn_inner_one, hom_qhn_outer]

/-- For every u the admissible w have the mass vol(𝒪). -/
theorem hom_qhn_fiber_mass (hu : HomQhnUltra K) (u : K) :
    ∫⁻ w in {w | homLmjMax (u, 1) * homLmjMax (w, 1) ≤ homLmjAbs (u - w)},
      ENNReal.ofReal ((homLmjMax (w, 1) ^ 2)⁻¹) ∂μ = homQhnVol μ := by
  have hmax (w : K) : homLmjMax (w, 1) = max (homLmjAbs w) 1 := by simp [homLmjMax]
  have hn := hom_ohc_abs_neg (hom_lmj_abs_nonneg (K := K))
  by_cases h : homLmjAbs u ≤ 1
  · -- translate w by u
    have hS : {w | homLmjMax (u, 1) * homLmjMax (w, 1) ≤ homLmjAbs (u - w)} =
        {w | homLmjAbs (w - u) < 1}ᶜ := by
      ext w
      simp only [mem_setOf_eq, mem_compl_iff, not_lt, hmax, max_eq_right h, one_mul]
      have h1 : homLmjAbs (w - u) = homLmjAbs (u - w) := by rw [← hn, neg_sub]
      rw [h1]
      refine ⟨fun h2 => (le_max_right _ _).trans h2, fun h2 => ?_⟩
      by_cases h3 : homLmjAbs w ≤ 1
      · rwa [max_eq_right h3]
      · have h4 := not_le.mp h3
        rw [(hom_qhn_sub hu (h.trans_lt h4)).1, max_eq_left h4.le]
    have hlt : MeasurableSet {w : K | homLmjAbs (w - u) < 1} :=
      measurableSet_lt (hom_lmj_abs_measurable.comp (measurable_sub_const u)) measurable_const
    rw [hS, ← lintegral_indicator hlt.compl, ← lintegral_add_right_eq_self _ u]
    have h1 (w : K) : {w : K | homLmjAbs (w - u) < 1}ᶜ.indicator
        (fun w => ENNReal.ofReal ((homLmjMax (w, 1) ^ 2)⁻¹)) (w + u) =
        {w : K | homLmjAbs w < 1}ᶜ.indicator
          (fun w => ENNReal.ofReal ((homLmjMax (w, 1) ^ 2)⁻¹)) w := by
      have h2 : homLmjMax (w + u, 1) = homLmjMax (w, 1) := by
        rw [hmax, hmax]
        by_cases h3 : homLmjAbs w ≤ 1
        · rw [max_eq_right h3, max_eq_right ((hu w u).trans (max_le h3 h))]
        · have h4 := (hom_qhn_sub hu (x := -u) (y := w)
            (by rw [hn]; exact h.trans_lt (not_le.mp h3))).2
          rw [sub_neg_eq_add] at h4
          rw [h4]
      by_cases h3 : homLmjAbs w < 1
      · rw [indicator_of_not_mem, indicator_of_not_mem] <;> simpa using h3
      · rw [indicator_of_mem, indicator_of_mem, h2] <;> simpa using h3
    simp only [h1]
    rw [lintegral_indicator hom_qhn_lt_measurable.compl]
    have h2 := lintegral_add_compl (μ := μ)
      (fun w : K => ENNReal.ofReal ((homLmjMax (w, 1) ^ 2)⁻¹)) hom_qhn_lt_measurable
    have h3 : ∫⁻ w in {w : K | homLmjAbs w < 1},
        ENNReal.ofReal ((homLmjMax (w, 1) ^ 2)⁻¹) ∂μ = homQhnVolMax μ := by
      rw [setLIntegral_congr_fun hom_qhn_lt_measurable (g := fun _ => 1)
        (Eventually.of_forall fun w hw => ?_), setLIntegral_one, homQhnVolMax]
      have h : homLmjAbs w < 1 := hw
      simp [hmax, h.le]
    rw [h3, hom_qhn_line_mass μ, add_comm] at h2
    refine (ENNReal.add_left_inj ?_).mp h2
    exact ne_top_of_le_ne_top (hom_qhn_vol_ne μ).2 (measure_mono fun x hx =>
      le_of_lt (show homLmjAbs x < 1 from hx))
  · have h1 := not_le.mp h
    have hS : {w | homLmjMax (u, 1) * homLmjMax (w, 1) ≤ homLmjAbs (u - w)} =
        {w | homLmjAbs w ≤ 1} := by
      ext w
      simp only [mem_setOf_eq, hmax, max_eq_left h1.le]
      constructor
      · intro h2
        refine le_of_not_lt fun h3 => ?_
        rw [max_eq_left h3.le] at h2
        have h4 := hu u (-w)
        rw [hn, ← sub_eq_add_neg] at h4
        have h5 := h2.trans h4
        rcases le_max_iff.mp h5 with h6 | h6 <;> nlinarith
      · intro h2
        rw [max_eq_right h2, mul_one, (hom_qhn_sub hu (h2.trans_lt h1)).2]
    rw [hS, hom_qhn_inner_one]

/-- **The mass of the integral points of T\SL₂** at a nonarchimedean place: vol(𝒪)(vol(𝒪) + vol(𝔪)),
which is (1 + 1/q) vol(𝒪)². -/
theorem hom_qhn_quadric_mass (hu : HomQhnUltra K) :
    homRmjQuadric μ {M | HomOhcIntegral homLmjAbs M.1} =
      homQhnVol μ * (homQhnVol μ + homQhnVolMax μ) := by
  let e : K → ℝ≥0∞ := fun u => ENNReal.ofReal ((homLmjMax (u, 1) ^ 2)⁻¹)
  have he : Measurable e := hom_rmj_line_measurable
  have hm : Measurable fun u : K => homLmjMax (u, 1) :=
    (hom_lmj_max_norm (K := K)).measurable.comp (measurable_id.prodMk measurable_const)
  let A : Set (K × K) := {p | homLmjMax (p.1, 1) * homLmjMax (p.2, 1) ≤ homLmjAbs (p.1 - p.2)}
  have hA : MeasurableSet A := measurableSet_le ((hm.comp measurable_fst).mul
    (hm.comp measurable_snd)) (hom_lmj_abs_measurable.comp (measurable_fst.sub measurable_snd))
  have h1 : homRmjChart ⁻¹' {M : HomOhcQuadric K | HomOhcIntegral homLmjAbs M.1}
      =ᵐ[μ.prod μ] A := by
    refine eventuallyEq_set.mpr ?_
    filter_upwards [show ∀ᵐ p ∂μ.prod μ, ¬ p.1 = p.2 from
      measure_mono_null (fun p hp => not_not.mp hp) (hom_rmj_diagonal_null μ)] with p hp
    exact hom_qhn_integral_chart hp
  have h2 (p : K × K) : ENNReal.ofReal ((homLmjMax (p.1, 1) ^ 2)⁻¹ *
      (homLmjMax (p.2, 1) ^ 2)⁻¹) = e p.1 * e p.2 :=
    ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))
  rw [homRmjQuadric, Measure.map_apply hom_rmj_chart_measurable hom_rmj_integral_measurable,
    withDensity_apply _ (hom_rmj_chart_measurable hom_rmj_integral_measurable),
    setLIntegral_congr h1, ← lintegral_indicator hA]
  simp only [h2]
  have h3 : Measurable (A.indicator fun p : K × K => e p.1 * e p.2) :=
    ((he.comp measurable_fst).mul (he.comp measurable_snd)).indicator hA
  rw [lintegral_prod _ h3.aemeasurable]
  have h4 (u : K) : ∫⁻ w, A.indicator (fun p : K × K => e p.1 * e p.2) (u, w) ∂μ =
      e u * homQhnVol μ := by
    have h5 : MeasurableSet {w | homLmjMax (u, 1) * homLmjMax (w, 1) ≤ homLmjAbs (u - w)} :=
      hA.preimage measurable_prodMk_left
    rw [← hom_qhn_fiber_mass μ hu u, ← lintegral_const_mul _ he, ← lintegral_indicator h5]
    rfl
  simp only [h4]
  rw [lintegral_mul_const _ he, hom_qhn_line_mass, mul_comm]

end Local


section Torus

open Matrix MulOpposite
open scoped RightActions

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsAddHaarMeasure]

omit [ProperSpace K] in
theorem hom_qhn_units_embedding : MeasurableEmbedding (Units.val : Kˣ → K) where
  injective := Units.ext
  measurable := comap_measurable _
  measurableSet_image' := by
    rintro _ ⟨B, hB, rfl⟩
    rw [image_preimage_eq_inter_range]
    have h : range (Units.val : Kˣ → K) = {0}ᶜ := by
      ext x
      exact ⟨by rintro ⟨t, rfl⟩; exact t.ne_zero, fun hx => ⟨Units.mk0 x hx, rfl⟩⟩
    rw [h]
    exact hB.inter (measurableSet_singleton 0).compl

/-- The multiplicative Haar measure |t|⁻¹ dt on the torus T(K) = Kˣ. -/
noncomputable def homQhnTorus : Measure Kˣ :=
  (μ.comap Units.val).withDensity fun t => ENNReal.ofReal (homLmjAbs (t : K))⁻¹

theorem hom_qhn_inv_measurable : Measurable fun b : K => ENNReal.ofReal (homLmjAbs b)⁻¹ :=
  hom_lmj_abs_measurable.inv.ennreal_ofReal

omit [μ.IsAddHaarMeasure] in
/-- Integration on the torus: ∫ F(t) d^×t = ∫ |b|⁻¹ F(b) db. -/
theorem hom_qhn_torus_lintegral {F : K → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F (t : K) ∂homQhnTorus μ = ∫⁻ b, ENNReal.ofReal (homLmjAbs b)⁻¹ * F b ∂μ := by
  have he := hom_qhn_units_embedding (K := K)
  have h1 : Measurable fun b : K => ENNReal.ofReal (homLmjAbs b)⁻¹ * F b :=
    hom_qhn_inv_measurable.mul hF
  refine (lintegral_withDensity_eq_lintegral_mul _
    (f := fun t : Kˣ => ENNReal.ofReal (homLmjAbs (t : K))⁻¹)
    (hom_qhn_inv_measurable.comp he.measurable) (g := fun t : Kˣ => F t)
    (hF.comp he.measurable)).trans ?_
  have h2 : ∫⁻ t : Kˣ, ENNReal.ofReal (homLmjAbs (t : K))⁻¹ * F t ∂μ.comap Units.val =
      ∫⁻ b, ENNReal.ofReal (homLmjAbs b)⁻¹ * F b ∂(μ.comap Units.val).map Units.val :=
    (lintegral_map h1 he.measurable).symm
  refine h2.trans ?_
  rw [he.map_comap]
  refine setLIntegral_eq_of_support_subset fun b hb => ?_
  by_cases h3 : b = 0
  · simp [h3] at hb
  · exact ⟨Units.mk0 b h3, rfl⟩

/-- The measure d^×t is invariant. -/
theorem hom_qhn_torus_shift (s : Kˣ) {F : K → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F ((t : K) * s) ∂homQhnTorus μ = ∫⁻ t, F (t : K) ∂homQhnTorus μ := by
  have h1 : Measurable fun b : K => ENNReal.ofReal (homLmjAbs b)⁻¹ * F b :=
    hom_qhn_inv_measurable.mul hF
  have hs := hom_lmj_abs_pos s.ne_zero
  rw [hom_qhn_torus_lintegral μ (F := fun b => F (b * s)) (hF.comp (measurable_mul_const _)),
    hom_qhn_torus_lintegral μ hF]
  have h2 := hom_lmj_affine μ s.ne_zero 0 h1
  simp only [add_zero] at h2
  have h3 (b : K) : ENNReal.ofReal (homLmjAbs b)⁻¹ * F (b * s) =
      ENNReal.ofReal (homLmjAbs (s : K)) *
        (ENNReal.ofReal (homLmjAbs (b * s))⁻¹ * F (b * s)) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hs.le, map_mul, mul_inv, mul_left_comm,
      mul_inv_cancel₀ hs.ne', mul_one]
  simp only [h3]
  have h4 : Measurable fun b : K => ENNReal.ofReal (homLmjAbs (b * s))⁻¹ * F (b * s) :=
    h1.comp (measurable_mul_const _)
  rw [lintegral_const_mul _ h4, h2, ← mul_assoc, ← ENNReal.ofReal_mul hs.le, ← map_mul,
    mul_inv_cancel₀ s.ne_zero, map_one, ENNReal.ofReal_one, one_mul]

instance homQhnUnitsMul : MeasurableMul₂ Kˣ :=
  ⟨(hom_qhn_units_embedding (K := K)).measurable_comp_iff.mp
    (((hom_qhn_units_embedding (K := K)).measurable.comp measurable_fst).mul
      ((hom_qhn_units_embedding (K := K)).measurable.comp measurable_snd))⟩

omit [ProperSpace K] in
theorem hom_qhn_units_inv : Measurable fun t : Kˣ => ((t⁻¹ : Kˣ) : K) := by
  simp only [Units.val_inv_eq_inv_val]
  exact (hom_qhn_units_embedding (K := K)).measurable.inv

instance homQhnUnitsInv : MeasurableInv Kˣ :=
  ⟨(hom_qhn_units_embedding (K := K)).measurable_comp_iff.mp hom_qhn_units_inv⟩

omit [μ.IsAddHaarMeasure] in
/-- The measure of a set of units. -/
theorem hom_qhn_torus_set {B : Set K} (hB : MeasurableSet B) :
    homQhnTorus μ (Units.val ⁻¹' B) = ∫⁻ t, B.indicator 1 (t : K) ∂homQhnTorus μ := by
  rw [← lintegral_indicator_one ((hom_qhn_units_embedding (K := K)).measurable hB)]
  rfl

instance homQhnTorusInvariant : (homQhnTorus μ).IsMulRightInvariant := by
  refine ⟨fun s => ?_⟩
  ext S hS
  obtain ⟨B, hB, rfl⟩ := hS
  have h1 : (fun t : Kˣ => t * s) ⁻¹' (Units.val ⁻¹' B) =
      Units.val ⁻¹' ((fun b : K => b * s) ⁻¹' B) := rfl
  rw [Measure.map_apply (measurable_mul_const s) ((hom_qhn_units_embedding (K := K)).measurable hB),
    h1, hom_qhn_torus_set μ (measurable_mul_const (s : K) hB), hom_qhn_torus_set μ hB]
  exact hom_qhn_torus_shift μ s (measurable_one.indicator hB)

omit [μ.IsAddHaarMeasure] in
/-- The mass of 𝒪ˣ: vol(𝒪) − vol(𝔪). -/
theorem hom_qhn_torus_mass : homQhnTorus μ {t | homLmjAbs (t : K) = 1} + homQhnVolMax μ =
    homQhnVol μ := by
  have hB : MeasurableSet {b : K | homLmjAbs b = 1} :=
    measurableSet_eq_fun hom_lmj_abs_measurable measurable_const
  have h1 : homQhnTorus μ {t | homLmjAbs (t : K) = 1} = μ {b | homLmjAbs b = 1} := by
    have h2 := hom_qhn_torus_set μ hB
    rw [hom_qhn_torus_lintegral μ (measurable_one.indicator hB)] at h2
    refine h2.trans ?_
    rw [← lintegral_indicator_one hB]
    refine lintegral_congr fun b => ?_
    by_cases h : homLmjAbs b = 1
    · rw [h, inv_one, ENNReal.ofReal_one, one_mul]
    · rw [indicator_of_not_mem (by simpa using h), mul_zero]
  rw [h1, homQhnVolMax, homQhnVol, ← measure_union _ hom_qhn_lt_measurable]
  · congr 1
    ext b
    simp [le_iff_eq_or_lt]
  · exact disjoint_left.mpr fun b (hb : _ = _) (hb' : _ < _) => hb'.ne hb

instance homQhnTorusSigma : SigmaFinite (homQhnTorus μ) := by
  haveI : SigmaFinite (μ.comap (Units.val : Kˣ → K)) := by
    refine Measure.sigmaFinite_of_countable
      (S := range fun n => (Units.val : Kˣ → K) ⁻¹' spanningSets μ n) (countable_range _) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      rw [(hom_qhn_units_embedding (K := K)).comap_apply]
      exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top μ n)
    · refine eq_univ_of_forall fun t => ?_
      have h : (t : K) ∈ ⋃ n, spanningSets μ n := by rw [iUnion_spanningSets]; trivial
      obtain ⟨n, hn⟩ := mem_iUnion.mp h
      exact ⟨_, ⟨n, rfl⟩, hn⟩
  exact SigmaFinite.withDensity_ofReal _

end Torus

section Group

open Matrix MulOpposite
open scoped RightActions

variable {K : Type*}

section Algebra

variable [Field K]

open Classical in
/-- The coordinates (b, a, d) on SL₂, where b ≠ 0: the matrix (a, b; (a d − 1)/b, d). For b = 0 the
value is 1, by convention. -/
noncomputable def homQhnEntries (p : K × K × K) : SpecialLinearGroup (Fin 2) K :=
  if h : p.1 = 0 then 1 else
    ⟨!![p.2.1, p.1; (p.2.1 * p.2.2 - 1) / p.1, p.2.2], by
      rw [det_fin_two_of, mul_div_cancel₀ _ h]; ring⟩

theorem hom_qhn_entries_val {p : K × K × K} (h : p.1 ≠ 0) : (homQhnEntries p).1 =
    !![p.2.1, p.1; (p.2.1 * p.2.2 - 1) / p.1, p.2.2] := by simp [homQhnEntries, h]

/-- A matrix over the point (u, w) is determined by u, w and its entry b. -/
theorem hom_qhn_entries_eq {g : SpecialLinearGroup (Fin 2) K} {p : K × K} (hp : p.1 ≠ p.2)
    (h : (homOhcBase K).pt <• g = homRmjChart p) : g.1 0 1 ≠ 0 ∧
      g = homQhnEntries (g.1 0 1, p.1 * g.1 0 1, (g.1 0 1 * (p.1 - p.2))⁻¹) := by
  have h0 := sub_ne_zero.mpr hp
  have h1 := congrArg Subtype.val h
  rw [hom_ohc_base_act, hom_rmj_chart_val hp] at h1
  have h2 : g.1 1 1 * g.1 0 0 = (p.1 - p.2)⁻¹ * p.1 := by simpa using congrFun (congrFun h1 0) 0
  have h3 : g.1 1 1 * g.1 0 1 = (p.1 - p.2)⁻¹ := by simpa using congrFun (congrFun h1 0) 1
  have h4 : g.1 1 1 * g.1 0 1 ≠ 0 := h3 ▸ inv_ne_zero h0
  have h5 : g.1 0 1 ≠ 0 := right_ne_zero_of_mul h4
  have h6 : g.1 1 1 ≠ 0 := left_ne_zero_of_mul h4
  have h7 : g.1 0 0 = p.1 * g.1 0 1 := mul_left_cancel₀ h6 (by rw [h2, ← h3]; ring)
  have h8 : g.1 1 1 = (g.1 0 1 * (p.1 - p.2))⁻¹ := by
    rw [mul_inv, ← h3, mul_comm (g.1 1 1), ← mul_assoc, inv_mul_cancel₀ h5, one_mul]
  have hd := hom_lmj_det g
  refine ⟨h5, Subtype.ext ?_⟩
  rw [hom_qhn_entries_val h5]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa using h7
  · simp
  · show g.1 1 0 = (p.1 * g.1 0 1 * (g.1 0 1 * (p.1 - p.2))⁻¹ - 1) / g.1 0 1
    rw [← h7, ← h8, eq_div_iff h5]
    linear_combination -hd
  · simpa using h8

end Algebra

variable [NontriviallyNormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

theorem hom_qhn_entries_measurable : Measurable (homQhnEntries (K := K)) := by
  classical
  refine hom_lmj_measurable_group fun i j => ?_
  have h1 : (fun p : K × K × K => (homQhnEntries p).1 i j) = fun p => if p.1 = 0 then
      (1 : Matrix (Fin 2) (Fin 2) K) i j else
      (!![p.2.1, p.1; (p.2.1 * p.2.2 - 1) / p.1, p.2.2] : Matrix _ _ K) i j := by
    funext p
    by_cases h : p.1 = 0
    · simp [homQhnEntries, h]
    · rw [hom_qhn_entries_val h, if_neg h]
  rw [h1]
  refine Measurable.ite (measurable_fst (measurableSet_singleton 0)) measurable_const ?_
  have h2 : Measurable fun p : K × K × K => p.2.1 := measurable_snd.fst
  have h3 : Measurable fun p : K × K × K => p.2.2 := measurable_snd.snd
  fin_cases i <;> fin_cases j
  · exact h2
  · exact measurable_fst
  · exact ((h2.mul h3).sub_const 1).div measurable_fst
  · exact h3

variable (μ : Measure K) [μ.IsAddHaarMeasure]

/-- The Haar measure of SL₂(K) given by the invariant form da ∧ db ∧ dd / b. -/
noncomputable def homQhnGroup : Measure (SpecialLinearGroup (Fin 2) K) :=
  ((μ.prod (μ.prod μ)).withDensity fun p => ENNReal.ofReal (homLmjAbs p.1)⁻¹).map homQhnEntries

omit [μ.IsAddHaarMeasure] in
theorem hom_qhn_group_lintegral [SFinite μ] {f : SpecialLinearGroup (Fin 2) K → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ g, f g ∂homQhnGroup μ =
      ∫⁻ b, ENNReal.ofReal (homLmjAbs b)⁻¹ * ∫⁻ a, ∫⁻ d, f (homQhnEntries (b, a, d)) ∂μ ∂μ ∂μ := by
  have h1 : Measurable fun p : K × K × K => f (homQhnEntries p) :=
    hf.comp hom_qhn_entries_measurable
  have h2 : Measurable fun p : K × K × K => ENNReal.ofReal (homLmjAbs p.1)⁻¹ :=
    hom_qhn_inv_measurable.comp measurable_fst
  rw [homQhnGroup, lintegral_map hf hom_qhn_entries_measurable,
    lintegral_withDensity_eq_lintegral_mul _ h2 h1]
  refine (lintegral_prod _ (h2.mul h1).aemeasurable).trans (lintegral_congr fun b => ?_)
  have h3 : Measurable fun q : K × K => f (homQhnEntries (b, q)) := h1.comp measurable_prodMk_left
  simp only [Pi.mul_apply]
  rw [lintegral_const_mul _ h3, lintegral_prod _ h3.aemeasurable]

/-- The change of variables (b, a, d) = (b, u b, (b (u − w))⁻¹): the form da db dd / b becomes
(u − w)⁻² du dw db / b. -/
theorem hom_qhn_group_coordinates {f : SpecialLinearGroup (Fin 2) K → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂homQhnGroup μ = ∫⁻ b, ENNReal.ofReal (homLmjAbs b)⁻¹ *
      ∫⁻ u, ∫⁻ w, ENNReal.ofReal (homLmjAbs (u - w)⁻¹ ^ 2) *
        f (homQhnEntries (b, u * b, (b * (u - w))⁻¹)) ∂μ ∂μ ∂μ := by
  have h0 : Measurable fun p : K × K × K => f (homQhnEntries p) :=
    hf.comp hom_qhn_entries_measurable
  rw [hom_qhn_group_lintegral μ hf]
  refine lintegral_congr fun b => ?_
  by_cases hb : b = 0
  · simp [hb]
  congr 1
  have hb1 := hom_lmj_abs_pos hb
  -- the variable d
  have h1 (a : K) {u : K} : ∫⁻ d, f (homQhnEntries (b, a, d)) ∂μ =
      ENNReal.ofReal (homLmjAbs b)⁻¹ * ∫⁻ w, ENNReal.ofReal (homLmjAbs (u - w)⁻¹ ^ 2) *
        f (homQhnEntries (b, a, (b * (u - w))⁻¹)) ∂μ := by
    have h2 : Measurable fun d => f (homQhnEntries (b, a, d)) := h0.comp (by fun_prop)
    have h3 : Measurable fun x : K => ENNReal.ofReal (homLmjAbs (x ^ 2)⁻¹) *
        f (homQhnEntries (b, a, -x⁻¹)) :=
      (hom_lmj_abs_measurable.comp
        (by fun_prop : Measurable fun x : K => (x ^ 2)⁻¹)).ennreal_ofReal.mul
          (h2.comp measurable_inv.neg)
    have h4 := hom_lmj_affine μ hb (-(u * b)) h3
    have h5 := hom_qhn_invert μ h2
    have h6 : Measurable fun w : K => ENNReal.ofReal (homLmjAbs (u - w)⁻¹ ^ 2) *
        f (homQhnEntries (b, a, (b * (u - w))⁻¹)) :=
      ((hom_lmj_abs_measurable.comp (by fun_prop : Measurable fun w : K => (u - w)⁻¹)).pow_const
        2).ennreal_ofReal.mul (h2.comp (by fun_prop))
    have h7 (w : K) : ENNReal.ofReal (homLmjAbs ((w * b + -(u * b)) ^ 2)⁻¹) *
        f (homQhnEntries (b, a, -(w * b + -(u * b))⁻¹)) = ENNReal.ofReal ((homLmjAbs b)⁻¹ ^ 2) *
          (ENNReal.ofReal (homLmjAbs (u - w)⁻¹ ^ 2) *
            f (homQhnEntries (b, a, (b * (u - w))⁻¹))) := by
      have e1 : w * b + -(u * b) = -(b * (u - w)) := by ring
      rw [e1, inv_neg, neg_neg, neg_sq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      simp only [map_inv₀, map_pow, map_mul]
      congr 2
      rw [mul_pow, mul_inv, inv_pow, inv_pow]
    simp only [h7] at h4
    rw [lintegral_const_mul _ h6, h5, map_inv₀] at h4
    have h8 := congrArg (fun x => ENNReal.ofReal (homLmjAbs b) * x) h4
    simp only [← mul_assoc] at h8
    rw [← ENNReal.ofReal_mul hb1.le, ← ENNReal.ofReal_mul hb1.le, mul_inv_cancel₀ hb1.ne',
      ENNReal.ofReal_one, one_mul, sq, ← mul_assoc, mul_inv_cancel₀ hb1.ne', one_mul] at h8
    exact h8.symm
  -- the variable a
  have h9 : Measurable fun a => ∫⁻ d, f (homQhnEntries (b, a, d)) ∂μ := by
    have : Measurable fun q : K × K => f (homQhnEntries (b, q)) := h0.comp measurable_prodMk_left
    exact this.lintegral_prod_right'
  have h10 := hom_lmj_affine μ hb 0 h9
  simp only [add_zero] at h10
  have h11 := congrArg (fun x => ENNReal.ofReal (homLmjAbs b) * x) h10
  simp only [← mul_assoc] at h11
  rw [← ENNReal.ofReal_mul hb1.le, map_inv₀, mul_inv_cancel₀ hb1.ne', ENNReal.ofReal_one,
    one_mul] at h11
  rw [← h11, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  rw [h1 (u * b) (u := u), ← mul_assoc, ← ENNReal.ofReal_mul hb1.le, mul_inv_cancel₀ hb1.ne',
    ENNReal.ofReal_one, one_mul]

/-- The point of ι(t) g is the point of g. -/
theorem hom_qhn_torus_act {k : Type*} [Field k] (t : kˣ) (g : SpecialLinearGroup (Fin 2) k) :
    (homOhcBase k).pt <• (homQohTorus k t * g) = (homOhcBase k).pt <• g := by
  rw [op_mul, MulAction.mul_smul, (hom_qoh_stabilizer_torus _).mpr ⟨t, rfl⟩]

/-- **The normalized disintegration at one place**, over every local field K: dg = exp(h) dν d^×t in
the coordinates g = ι(t) σ(y), for every measurable section σ of g ↦ z₀·g. Here dg is the measure of
the invariant form da ∧ db ∧ dd / b, ν the metric measure of T\SL₂, and the three measures are
formed with the same Haar measure of K. The constant is one. -/
theorem hom_qhn_local {σ : HomOhcQuadric K → SpecialLinearGroup (Fin 2) K} (hσ : Measurable σ)
    (hy : ∀ y, (homOhcBase K).pt <• σ y = y) :
    homQhnGroup μ = (((homRmjQuadric μ).prod (homQhnTorus μ)).map
      fun p => homQohTorus K p.2 * σ p.1).withDensity fun g =>
        ENNReal.ofReal (Real.exp (2 * Real.log (homRmjMax ((homOhcBase K).pt <• g)))) := by
  have hι : Measurable (homQohTorus K) := by
    refine hom_lmj_measurable_group fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact (hom_qhn_units_embedding (K := K)).measurable
    · exact measurable_const
    · exact measurable_const
    · exact hom_qhn_units_inv
  have hE : Measurable fun p : HomOhcQuadric K × Kˣ => homQohTorus K p.2 * σ p.1 :=
    (hι.comp measurable_snd).mul (hσ.comp measurable_fst)
  have hact : Measurable fun g : SpecialLinearGroup (Fin 2) K => (homOhcBase K).pt <• g := by
    refine hom_rmj_measurable_quadric fun i j => ?_
    simp only [hom_ohc_base_act]
    fin_cases i
    · exact (hom_lmj_entry 1 1).mul (hom_lmj_entry 0 j)
    · exact (hom_lmj_entry 1 0).neg.mul (hom_lmj_entry 0 j)
  have hden : Measurable fun M : HomOhcQuadric K =>
      ENNReal.ofReal (Real.exp (2 * Real.log (homRmjMax M))) :=
    ((hom_rmj_max_measurable.log.const_mul 2).exp).ennreal_ofReal
  have hdact : Measurable fun g : SpecialLinearGroup (Fin 2) K =>
      ENNReal.ofReal (Real.exp (2 * Real.log (homRmjMax ((homOhcBase K).pt <• g)))) :=
    hden.comp hact
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hdact hf]
  have hF : Measurable fun p : HomOhcQuadric K × Kˣ =>
      ENNReal.ofReal (Real.exp (2 * Real.log (homRmjMax p.1))) *
        f (homQohTorus K p.2 * σ p.1) := (hden.comp measurable_fst).mul (hf.comp hE)
  have h1 (p : HomOhcQuadric K × Kˣ) : ENNReal.ofReal (Real.exp (2 * Real.log (homRmjMax
      ((homOhcBase K).pt <• (homQohTorus K p.2 * σ p.1))))) * f (homQohTorus K p.2 * σ p.1) =
        ENNReal.ofReal (Real.exp (2 * Real.log (homRmjMax p.1))) *
          f (homQohTorus K p.2 * σ p.1) := by
    rw [hom_qhn_torus_act, hy]
  refine Eq.trans ?_ ((lintegral_map (hdact.mul hf) hE).trans (lintegral_congr h1)).symm
  rw [lintegral_prod _ hF.aemeasurable]
  have hG : Measurable fun M : HomOhcQuadric K => ∫⁻ t, ENNReal.ofReal
      (Real.exp (2 * Real.log (homRmjMax M))) * f (homQohTorus K t * σ M) ∂homQhnTorus μ :=
    hF.lintegral_prod_right'
  have hN : Measurable fun p : K × K => ENNReal.ofReal
      ((homLmjMax (p.1, 1) ^ 2)⁻¹ * (homLmjMax (p.2, 1) ^ 2)⁻¹) := by
    have h1 : Measurable fun u : K => homLmjMax (u, 1) :=
      (hom_lmj_max_norm (K := K)).measurable.comp (measurable_id.prodMk measurable_const)
    exact (((h1.comp measurable_fst).pow_const 2).inv.mul
      ((h1.comp measurable_snd).pow_const 2).inv).ennreal_ofReal
  rw [homRmjQuadric, lintegral_map hG hom_rmj_chart_measurable]
  -- the integrand over the point (u, w)
  let Φ : (K × K) × K → ℝ≥0∞ := fun q => ENNReal.ofReal (homLmjAbs (q.1.1 - q.1.2)⁻¹ ^ 2) *
    f (homQhnEntries (q.2, q.1.1 * q.2, (q.2 * (q.1.1 - q.1.2))⁻¹))
  have hΦ : Measurable Φ := by
    refine Measurable.mul ?_ (hf.comp (hom_qhn_entries_measurable.comp (by fun_prop)))
    exact ((hom_lmj_abs_measurable.comp (by fun_prop :
      Measurable fun q : (K × K) × K => (q.1.1 - q.1.2)⁻¹)).pow_const 2).ennreal_ofReal
  have h2 : ∀ᵐ p ∂μ.prod μ, ENNReal.ofReal
      ((homLmjMax (p.1, 1) ^ 2)⁻¹ * (homLmjMax (p.2, 1) ^ 2)⁻¹) * (∫⁻ t, ENNReal.ofReal
        (Real.exp (2 * Real.log (homRmjMax (homRmjChart p)))) *
          f (homQohTorus K t * σ (homRmjChart p)) ∂homQhnTorus μ) =
      ∫⁻ b, ENNReal.ofReal (homLmjAbs b)⁻¹ * Φ (p, b) ∂μ := by
    filter_upwards [show ∀ᵐ p ∂μ.prod μ, ¬ p.1 = p.2 from
      measure_mono_null (fun p hp => not_not.mp hp) (hom_rmj_diagonal_null μ)] with p hp
    have h3 : ENNReal.ofReal ((homLmjMax (p.1, 1) ^ 2)⁻¹ * (homLmjMax (p.2, 1) ^ 2)⁻¹) *
        ENNReal.ofReal (Real.exp (2 * Real.log (homRmjMax (homRmjChart p)))) =
          ENNReal.ofReal (homLmjAbs (p.1 - p.2)⁻¹ ^ 2) := by
      have e1 := (hom_lmj_abs_pos (inv_ne_zero (sub_ne_zero.mpr hp))).ne'
      have e2 := ((hom_lmj_max_norm (K := K)).pos _ (hom_lmj_chart_ne p.1)).ne'
      have e3 := ((hom_lmj_max_norm (K := K)).pos _ (hom_lmj_chart_ne p.2)).ne'
      have e4 : Real.exp (2 * Real.log (homRmjMax (homRmjChart p))) =
          homRmjMax (homRmjChart p) ^ 2 := by
        rw [two_mul, Real.exp_add, Real.exp_log (hom_rmj_max_pos _), sq]
      rw [← ENNReal.ofReal_mul (by positivity), e4, hom_rmj_max_chart hp]
      generalize homLmjAbs (p.1 - p.2)⁻¹ = A at e1 ⊢
      congr 1
      field_simp
      ring
    obtain ⟨h4, h5⟩ := hom_qhn_entries_eq hp (hy (homRmjChart p))
    have h6 (t : Kˣ) : homQohTorus K t * σ (homRmjChart p) = homQhnEntries
        ((t : K) * Units.mk0 _ h4, p.1 * (t * Units.mk0 _ h4),
          ((t : K) * Units.mk0 _ h4 * (p.1 - p.2))⁻¹) := by
      have h7 := (hom_qhn_entries_eq hp (g := homQohTorus K t * σ (homRmjChart p))
        ((hom_qhn_torus_act t _).trans (hy _))).2
      have h8 : (homQohTorus K t * σ (homRmjChart p)).1 0 1 = (t : K) * Units.mk0 _ h4 := by
        simp [homQohTorus, mul_apply, Fin.sum_univ_two]
      rwa [h8] at h7
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, h3]
    simp only [h6]
    have h9 : Measurable fun b : K => f (homQhnEntries (b, p.1 * b, (b * (p.1 - p.2))⁻¹)) :=
      hf.comp (hom_qhn_entries_measurable.comp (by fun_prop))
    rw [hom_qhn_torus_shift μ (Units.mk0 _ h4) h9, hom_qhn_torus_lintegral μ h9,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun b => ?_
    simp only [Φ]
    ring
  have h3 := lintegral_congr_ae h2
  refine Eq.trans ?_ ((lintegral_withDensity_eq_lintegral_mul _ hN
    (hG.comp hom_rmj_chart_measurable)).trans h3).symm
  have h5 : Measurable fun q : (K × K) × K => ENNReal.ofReal (homLmjAbs q.2)⁻¹ * Φ q :=
    (hom_qhn_inv_measurable.comp measurable_snd).mul hΦ
  rw [lintegral_lintegral_swap (f := fun (p : K × K) (b : K) =>
    ENNReal.ofReal (homLmjAbs b)⁻¹ * Φ (p, b)) h5.aemeasurable, hom_qhn_group_coordinates μ hf]
  refine lintegral_congr fun b => ?_
  have h4 : Measurable fun p : K × K => Φ (p, b) := hΦ.comp measurable_prodMk_right
  rw [lintegral_const_mul _ h4, lintegral_prod _ h4.aemeasurable]

end Group


section Lift

open Matrix MulOpposite
open scoped RightActions

/-- The transformation law, in terms of a section, for a transitive action. -/
theorem hom_qhn_section_law {G Y : Type*} [Group G] [MeasurableSpace Y] {act : G → Y} {c : G → ℝ}
    {ν : Measure Y} (h : HomRhdMetric act c ν) {σ : Y → G} (hy : ∀ y, act (σ y) = y) (x : G) :
    ν.map (fun y => act (σ y * x)) =
      ν.withDensity fun y => ENNReal.ofReal (Real.exp (c (σ y) - c (σ y * x⁻¹))) := by
  obtain ⟨t, j, -, -, hat, hjc, hm⟩ := h x
  have h1 : range act = univ := eq_univ_of_forall fun y => ⟨σ y, hy y⟩
  rw [h1, Measure.restrict_univ] at hm
  have h2 : (fun y => act (σ y * x)) = t := funext fun y => by rw [hat, hy]
  have h3 : (fun y => ENNReal.ofReal (Real.exp (c (σ y) - c (σ y * x⁻¹)))) =
      fun y => ENNReal.ofReal (Real.exp (j y)) := funext fun y => by rw [← hjc, hy]
  rw [h2, h3, hm]

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K]

/-- One of the diagonal entries of a point is not zero, the larger one. -/
theorem hom_qhn_diag_ne (M : HomOhcQuadric K) :
    (homLmjAbs (M.1 1 1) ≤ homLmjAbs (M.1 0 0) → M.1 0 0 ≠ 0) ∧
      (¬ homLmjAbs (M.1 1 1) ≤ homLmjAbs (M.1 0 0) → M.1 1 1 ≠ 0) := by
  have h1 := M.2.1
  rw [trace_fin_two] at h1
  refine ⟨fun h h0 => ?_, fun h h0 => h ?_⟩
  · rw [h0, zero_add] at h1
    rw [h0, h1, map_one, map_zero] at h
    linarith
  · rw [h0, map_zero]; exact hom_lmj_abs_nonneg _

open Classical in
/-- A section of g ↦ z₀·g. It divides by the larger diagonal entry of M, so it maps integral points
to integral points at a nonarchimedean place. -/
noncomputable def homQhnLift (M : HomOhcQuadric K) : SpecialLinearGroup (Fin 2) K :=
  if h : homLmjAbs (M.1 1 1) ≤ homLmjAbs (M.1 0 0) then
    ⟨!![M.1 0 0, M.1 0 1; -(M.1 1 0 / M.1 0 0), 1], by
      have h3 := (hom_qhn_diag_ne M).1 h
      have h1 := M.2.1
      have h2 := M.2.2
      rw [trace_fin_two] at h1
      rw [det_fin_two] at h2
      rw [det_fin_two_of]
      field_simp
      linear_combination M.1 0 0 * h1 - h2⟩
  else
    ⟨!![M.1 1 0, M.1 1 1; -1, M.1 0 1 / M.1 1 1], by
      have h3 := (hom_qhn_diag_ne M).2 h
      have h1 := M.2.1
      have h2 := M.2.2
      rw [trace_fin_two] at h1
      rw [det_fin_two] at h2
      rw [det_fin_two_of]
      field_simp
      linear_combination M.1 1 1 * h1 - h2⟩

theorem hom_qhn_lift_act (M : HomOhcQuadric K) : (homOhcBase K).pt <• homQhnLift M = M := by
  have h2 := M.2.2
  rw [det_fin_two] at h2
  refine Subtype.ext ((hom_ohc_base_act _).trans ?_)
  by_cases h : homLmjAbs (M.1 1 1) ≤ homLmjAbs (M.1 0 0)
  · have h3 := (hom_qhn_diag_ne M).1 h
    simp only [homQhnLift, h, dif_pos]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h3]
    field_simp
    linear_combination -h2
  · have h3 := (hom_qhn_diag_ne M).2 h
    simp only [homQhnLift, h, dif_neg, not_false_eq_true]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h3]
    field_simp
    linear_combination -h2

/-- The section maps integral points to SL₂(𝒪). -/
theorem hom_qhn_lift_integral (hu : HomQhnUltra K) {M : HomOhcQuadric K}
    (hM : HomOhcIntegral homLmjAbs M.1) : HomOhcIntegral homLmjAbs (homQhnLift M).1 := by
  have hn := hom_ohc_abs_neg (hom_lmj_abs_nonneg (K := K))
  have h1 := M.2.1
  rw [trace_fin_two] at h1
  have h4 := hu (M.1 0 0) (M.1 1 1)
  rw [h1, map_one] at h4
  by_cases h : homLmjAbs (M.1 1 1) ≤ homLmjAbs (M.1 0 0)
  · have h5 : homLmjAbs (M.1 0 0) = 1 := le_antisymm (hM 0 0) (by rwa [max_eq_left h] at h4)
    simp only [homQhnLift, h, dif_pos]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hM 0 0
    · exact hM 0 1
    · simpa [hn, h5] using hM 1 0
    · simp
  · have h5 : homLmjAbs (M.1 1 1) = 1 :=
      le_antisymm (hM 1 1) (by rwa [max_eq_right (not_le.mp h).le] at h4)
    simp only [homQhnLift, h, dif_neg, not_false_eq_true]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hM 1 0
    · exact hM 1 1
    · simp [hn]
    · simpa [h5] using hM 0 1

/-- At a nonarchimedean place the integral matrices ι(t) σ(y) are those with t a unit and y
integral. -/
theorem hom_qhn_integral_split (hu : HomQhnUltra K) (t : Kˣ) (M : HomOhcQuadric K) :
    HomOhcIntegral homLmjAbs (homQohTorus K t * homQhnLift M).1 ↔
      HomOhcIntegral homLmjAbs M.1 ∧ homLmjAbs (t : K) = 1 := by
  have h0 := hom_lmj_abs_nonneg (K := K)
  have hb : HomOhcIntegral homLmjAbs (homOhcBase K).pt.1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [homOhcBase]
  have ht0 := hom_lmj_abs_pos t.ne_zero
  constructor
  · intro h
    have h1 : HomOhcIntegral homLmjAbs M.1 := by
      have h2 := hom_ohc_integral_mul hu h0 (hom_ohc_integral_mul hu h0
        (hom_ohc_integral_inv h0 h) hb) h
      have h3 := (hom_qhn_torus_act t (homQhnLift M)).trans (hom_qhn_lift_act M)
      rw [← h3]
      exact h2
    have h2 : HomOhcIntegral homLmjAbs (homQohTorus K t).1 := by
      have h3 := hom_ohc_integral_mul hu h0 h
        (hom_ohc_integral_inv h0 (hom_qhn_lift_integral hu h1))
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel_right] at h3
      exact h3
    refine ⟨h1, le_antisymm (h2 0 0) ?_⟩
    have h3 : homLmjAbs ((t⁻¹ : Kˣ) : K) ≤ 1 := h2 1 1
    rw [Units.val_inv_eq_inv_val, map_inv₀] at h3
    exact (inv_le_one₀ ht0).mp h3
  · rintro ⟨h1, h2⟩
    refine hom_ohc_integral_mul hu h0 (fun i j => ?_) (hom_qhn_lift_integral hu h1)
    fin_cases i <;> fin_cases j <;> simp [homQohTorus, h2]

variable [MeasurableSpace K] [BorelSpace K]

theorem hom_qhn_lift_measurable : Measurable (homQhnLift (K := K)) := by
  classical
  refine hom_lmj_measurable_group fun i j => ?_
  have h (i j : Fin 2) := hom_rmj_entry (K := K) i j
  have h1 : (fun M : HomOhcQuadric K => (homQhnLift M).1 i j) =
      fun M => if homLmjAbs (M.1 1 1) ≤ homLmjAbs (M.1 0 0) then
        (!![M.1 0 0, M.1 0 1; -(M.1 1 0 / M.1 0 0), 1] : Matrix _ _ K) i j else
        (!![M.1 1 0, M.1 1 1; -1, M.1 0 1 / M.1 1 1] : Matrix _ _ K) i j := by
    funext M
    unfold homQhnLift
    split_ifs <;> rfl
  rw [h1]
  refine Measurable.ite (measurableSet_le (hom_lmj_abs_measurable.comp (h 1 1))
    (hom_lmj_abs_measurable.comp (h 0 0))) ?_ ?_ <;> fin_cases i <;> fin_cases j
  · exact h 0 0
  · exact h 0 1
  · exact ((h 1 0).div (h 0 0)).neg
  · exact measurable_const
  · exact h 1 0
  · exact h 1 1
  · exact measurable_const
  · exact (h 0 1).div (h 1 1)

omit [ProperSpace K] in
theorem hom_qhn_torus_measurable : Measurable (homQohTorus K) := by
  refine hom_lmj_measurable_group fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact (hom_qhn_units_embedding (K := K)).measurable
  · exact measurable_const
  · exact measurable_const
  · exact hom_qhn_units_inv

theorem hom_qhn_act_measurable :
    Measurable fun g : SpecialLinearGroup (Fin 2) K => (homOhcBase K).pt <• g := by
  refine hom_rmj_measurable_quadric fun i j => ?_
  simp only [hom_ohc_base_act]
  fin_cases i
  · exact (hom_lmj_entry 1 1).mul (hom_lmj_entry 0 j)
  · exact (hom_lmj_entry 1 0).neg.mul (hom_lmj_entry 0 j)

/-- The torus is measurably embedded in SL₂(K). -/
theorem hom_qhn_torus_embedding : MeasurableEmbedding (homQohTorus K) where
  injective := hom_qoh_torus_injective
  measurable := hom_qhn_torus_measurable
  measurableSet_image' := by
    rintro _ ⟨B, hB, rfl⟩
    have h1 : homQohTorus K '' (Units.val ⁻¹' B) =
        {g | g.1 0 1 = 0} ∩ {g | g.1 1 0 = 0} ∩ {g | g.1 0 0 ∈ B} := by
      ext g
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨by simp [homQohTorus], by simp [homQohTorus]⟩, ht⟩
      · rintro ⟨⟨h2, h3⟩, h4⟩
        obtain ⟨t, rfl⟩ := (hom_qoh_stabilizer_torus g).mp ((hom_qoh_stabilizer g).mpr ⟨h2, h3⟩)
        exact ⟨t, h4, rfl⟩
    rw [h1]
    exact ((hom_lmj_entry 0 1 (measurableSet_singleton 0)).inter
      (hom_lmj_entry 1 0 (measurableSet_singleton 0))).inter (hom_lmj_entry 0 0 hB)

omit [ProperSpace K] [MeasurableSpace K] [BorelSpace K] in
/-- The fibers of g ↦ z₀·g are the cosets T g. -/
theorem hom_qhn_fiber (g g' : SpecialLinearGroup (Fin 2) K) :
    (homOhcBase K).pt <• g' = (homOhcBase K).pt <• g ↔ ∃ t, homQohTorus K t * g = g' := by
  constructor
  · intro h
    have h1 : (homOhcBase K).pt <• (g' * g⁻¹) = (homOhcBase K).pt := by
      rw [op_mul, MulAction.mul_smul, h, ← MulAction.mul_smul, ← op_mul, mul_inv_cancel, op_one,
        one_smul]
    obtain ⟨t, ht⟩ := (hom_qoh_stabilizer_torus _).mp h1
    exact ⟨t, by rw [ht, inv_mul_cancel_right]⟩
  · rintro ⟨t, rfl⟩
    exact hom_qhn_torus_act t g

variable (μ : Measure K) [μ.IsAddHaarMeasure]

/-- The measure of the form da ∧ db ∧ dd / b is σ-finite. -/
instance homQhnGroupSigma : SigmaFinite (homQhnGroup μ) := by
  rw [hom_qhn_local μ hom_qhn_lift_measurable hom_qhn_lift_act]
  haveI := (homRhdOrbit (homQohTorus K) hom_qhn_torus_embedding hom_qhn_act_measurable
    hom_qhn_lift_measurable hom_qhn_lift_act hom_qhn_fiber).sigmaFinite_map
      (μ := (homRmjQuadric μ).prod (homQhnTorus μ))
  haveI : SigmaFinite (((homRmjQuadric μ).prod (homQhnTorus μ)).map
    fun p => homQohTorus K p.2 * homQhnLift p.1) := this
  exact SigmaFinite.withDensity_ofReal _

/-- The measure of the form da ∧ db ∧ dd / b is right invariant on SL₂(K). This follows from
the disintegration and the law of the metric measure. -/
instance homQhnGroupInvariant : (homQhnGroup μ).IsMulRightInvariant := by
  rw [hom_qhn_local μ hom_qhn_lift_measurable hom_qhn_lift_act]
  refine hom_rhd_right_invariant (homQohTorus K) hom_qhn_torus_embedding hom_qhn_act_measurable
    hom_qhn_lift_measurable hom_qhn_lift_act hom_qhn_fiber
    (c := fun g => 2 * Real.log (homRmjMax ((homOhcBase K).pt <• g)))
    ((hom_rmj_max_measurable.comp hom_qhn_act_measurable).log.const_mul 2) (fun k g g' => ?_) _
    (hom_qhn_section_law (hom_rmj_quadric_metric μ) hom_qhn_lift_act) _
  simp only [hom_qhn_torus_act, sub_self]

theorem hom_qhn_group_integral_measurable :
    MeasurableSet {g : SpecialLinearGroup (Fin 2) K | HomOhcIntegral homLmjAbs g.1} := by
  simp only [HomOhcIntegral, setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    measurableSet_le (hom_lmj_abs_measurable.comp (hom_lmj_entry i j)) measurable_const

/-- **The factorization vol(SL₂(𝒪)) = ν(U(𝒪)) vol(𝒪ˣ)** at a nonarchimedean place. -/
theorem hom_qhn_group_mass (hu : HomQhnUltra K) :
    homQhnGroup μ {g | HomOhcIntegral homLmjAbs g.1} =
      homRmjQuadric μ {M | HomOhcIntegral homLmjAbs M.1} *
        homQhnTorus μ {t | homLmjAbs (t : K) = 1} := by
  have hS := hom_qhn_group_integral_measurable (K := K)
  have hE : Measurable fun p : HomOhcQuadric K × Kˣ => homQohTorus K p.2 * homQhnLift p.1 :=
    (hom_qhn_torus_measurable.comp measurable_snd).mul (hom_qhn_lift_measurable.comp measurable_fst)
  rw [hom_qhn_local μ hom_qhn_lift_measurable hom_qhn_lift_act, withDensity_apply _ hS,
    setLIntegral_congr_fun hS (g := fun _ => 1) (Eventually.of_forall fun g hg => ?_),
    setLIntegral_one, Measure.map_apply hE hS, ← Measure.prod_prod]
  · congr 1
    ext ⟨M, t⟩
    exact hom_qhn_integral_split hu t M
  · have h1 : HomOhcIntegral homLmjAbs ((homOhcBase K).pt <• g).1 := by
      have h0 := hom_lmj_abs_nonneg (K := K)
      refine hom_ohc_integral_mul hu h0 (hom_ohc_integral_mul hu h0
        (hom_ohc_integral_inv h0 hg) fun i j => ?_) hg
      fin_cases i <;> fin_cases j <;> simp [homOhcBase]
    have h2 : homRmjMax ((homOhcBase K).pt <• g) = 1 := hom_ohc_matMax_one hu _ h1
    simp only [h2, Real.log_one, mul_zero, Real.exp_zero, ENNReal.ofReal_one]

/-- The local masses in terms of q, for vol(𝔪) = vol(𝒪)/q, with the factor λ = (1 − 1/q)⁻¹:

* λ⁻¹ ν(U(𝒪)) = (1 − q⁻²) vol(𝒪)²;
* λ vol(𝒪ˣ) = vol(𝒪);
* vol(SL₂(𝒪)) = (1 − q⁻²) vol(𝒪)³, the product of the two. -/
theorem hom_qhn_local_masses (hu : HomQhnUltra K) {q : ℝ≥0} (hq : 1 < q)
    (hm : homQhnVolMax μ = (q : ℝ≥0∞)⁻¹ * homQhnVol μ) :
    ((1 - q⁻¹ : ℝ≥0) : ℝ≥0∞) * homRmjQuadric μ {M | HomOhcIntegral homLmjAbs M.1} =
        ((1 - q⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) * homQhnVol μ ^ 2 ∧
      (((1 - q⁻¹)⁻¹ : ℝ≥0) : ℝ≥0∞) * homQhnTorus μ {t | homLmjAbs (t : K) = 1} = homQhnVol μ ∧
      homQhnGroup μ {g | HomOhcIntegral homLmjAbs g.1} =
        ((1 - q⁻¹ ^ 2 : ℝ≥0) : ℝ≥0∞) * homQhnVol μ ^ 3 := by
  obtain ⟨h0, h1⟩ := hom_qhn_vol_ne μ
  lift homQhnVol μ to ℝ≥0 using h1 with V hV
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hq1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hq2 : q⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (zero_le _) hq1.le
  have hm' : homQhnVolMax μ = ((q⁻¹ * V : ℝ≥0) : ℝ≥0∞) := by
    rw [hm, ENNReal.coe_mul, ENNReal.coe_inv hq0]
  have h2 := hom_qhn_torus_mass μ
  rw [hm', ← hV] at h2
  have h3 : homQhnTorus μ {t | homLmjAbs (t : K) = 1} = (((1 - q⁻¹) * V : ℝ≥0) : ℝ≥0∞) := by
    refine (ENNReal.add_left_inj (ENNReal.coe_ne_top (r := q⁻¹ * V))).mp (h2.trans ?_)
    rw [← ENNReal.coe_add, ← add_mul, tsub_add_cancel_of_le hq1.le, one_mul]
  have h4 : homRmjQuadric μ {M | HomOhcIntegral homLmjAbs M.1} =
      (((1 + q⁻¹) * V ^ 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [hom_qhn_quadric_mass μ hu, hm', ← hV, ← ENNReal.coe_add, ← ENNReal.coe_mul]
    congr 1
    ring
  have h5 : (1 - q⁻¹) * (1 + q⁻¹) = 1 - q⁻¹ ^ 2 := by
    refine NNReal.coe_injective ?_
    rw [NNReal.coe_mul, NNReal.coe_sub hq1.le, NNReal.coe_sub hq2]
    push_cast
    ring
  have h6 : 1 - q⁻¹ ≠ 0 := (tsub_pos_of_lt hq1).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [h4, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← mul_assoc, h5]
  · rw [h3, ← ENNReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ h6, one_mul]
  · rw [hom_qhn_group_mass μ hu, h3, h4, ← ENNReal.coe_pow, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
      ← h5]
    congr 1
    ring

end Lift

/-! ### Finite products of σ-finite measures with densities -/

section FinitePi

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Multiplying by a positive density and by its inverse. -/
theorem hom_qhn_density_cancel {X : Type*} [MeasurableSpace X] (μ : Measure X) {w : X → ℝ}
    (hw : Measurable w) (h : ∀ x, 0 < w x) :
    (μ.withDensity fun x => ENNReal.ofReal (w x)).withDensity (fun x => ENNReal.ofReal (w x)⁻¹) =
      μ := by
  rw [← withDensity_mul _ hw.ennreal_ofReal hw.inv.ennreal_ofReal]
  have h1 : ((fun x => ENNReal.ofReal (w x)) * fun x => ENNReal.ofReal (w x)⁻¹) = 1 := by
    funext x
    simp only [Pi.mul_apply, Pi.one_apply]
    rw [← ENNReal.ofReal_mul (h x).le, mul_inv_cancel₀ (h x).ne', ENNReal.ofReal_one]
  rw [h1, withDensity_one]

/-- The product of measures with positive densities has the product density. The densities need not
be integrable. -/
theorem hom_qhn_pi_density (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] {f : ∀ i, X i → ℝ}
    (hf : ∀ i, Measurable (f i)) (h : ∀ i x, 0 < f i x) :
    (Measure.pi fun i => (μ i).withDensity fun x => ENNReal.ofReal (f i x)) =
      (Measure.pi μ).withDensity fun x => ENNReal.ofReal (∏ i, f i (x i)) := by
  have hg (i : ι) : ∃ g : X i → ℝ, Measurable g ∧ (∀ x, 0 < g x) ∧ Integrable g (μ i) ∧
      Integrable (fun x => f i x * g x) (μ i) := by
    haveI : SigmaFinite ((μ i).withDensity fun x => ENNReal.ofReal (1 + f i x)) :=
      SigmaFinite.withDensity_ofReal _
    obtain ⟨g, h1, h2, h3⟩ := exists_pos_lintegral_lt_of_sigmaFinite
      ((μ i).withDensity fun x => ENNReal.ofReal (1 + f i x)) one_ne_zero
    have h4 : Measurable fun x => (g x : ℝ) := h2.coe_nnreal_real
    have h5 : Measurable fun x => (1 + f i x) * (g x : ℝ) := ((hf i).const_add 1).mul h4
    have h6 : Integrable (fun x => (1 + f i x) * (g x : ℝ)) (μ i) := by
      refine ⟨h5.aestronglyMeasurable, ?_⟩
      have h0 (x) : 0 ≤ (1 + f i x) * (g x : ℝ) :=
        mul_nonneg (by linarith [h i x]) (g x).coe_nonneg
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)]
      refine lt_of_eq_of_lt ?_ (h3.trans ENNReal.one_lt_top)
      rw [lintegral_withDensity_eq_lintegral_mul _ ((hf i).const_add 1).ennreal_ofReal
        h2.coe_nnreal_ennreal]
      refine lintegral_congr fun x => ?_
      rw [Pi.mul_apply, ENNReal.ofReal_mul (by linarith [h i x]), ENNReal.ofReal_coe_nnreal]
    refine ⟨fun x => g x, h4, fun x => h1 x, ?_, ?_⟩
    · refine h6.mono' h4.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (g x).coe_nonneg]
      nlinarith [h i x, (g x).coe_nonneg]
    · refine h6.mono' ((hf i).mul h4).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      show ‖f i x * (g x : ℝ)‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (h i x).le (g x).coe_nonneg)]
      nlinarith [h i x, (g x).coe_nonneg]
  choose g hgm hg0 hgi hgf using hg
  have hP (f : ∀ i, X i → ℝ) (hf : ∀ i, Measurable (f i)) :
      Measurable fun x : ∀ i, X i => ∏ i, f i (x i) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  haveI (i : ι) : SigmaFinite ((μ i).withDensity fun x => ENNReal.ofReal (f i x)) :=
    SigmaFinite.withDensity_ofReal _
  have e1 (i : ι) : ((μ i).withDensity fun x => ENNReal.ofReal (f i x)).withDensity
      (fun x => ENNReal.ofReal (g i x)) =
        (μ i).withDensity fun x => ENNReal.ofReal (f i x * g i x) := by
    rw [← withDensity_mul _ (hf i).ennreal_ofReal (hgm i).ennreal_ofReal]
    congr 1
    funext x
    exact (ENNReal.ofReal_mul (h i x).le).symm
  have e2 := big_pi_density (fun i => (μ i).withDensity fun x => ENNReal.ofReal (f i x)) g
    (fun i => by
      refine ⟨(hgm i).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (hg0 i x).le),
        lintegral_withDensity_eq_lintegral_mul _ (hf i).ennreal_ofReal (hgm i).ennreal_ofReal]
      have h1 := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x =>
        (mul_pos (h i x) (hg0 i x)).le)).mp (hgf i).2
      refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) h1
      exact (ENNReal.ofReal_mul (h i x).le).symm) fun i x => (hg0 i x).le
  have e3 := big_pi_density μ (fun i x => f i x * g i x) hgf fun i x =>
    (mul_pos (h i x) (hg0 i x)).le
  unfold bumpMeasure at e2 e3
  simp only [e1] at e2
  have e4 := e2.trans e3.symm
  have e5 : (Measure.pi μ).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i) * g i (x i))) =
      ((Measure.pi μ).withDensity fun x => ENNReal.ofReal (∏ i, f i (x i))).withDensity
        fun x => ENNReal.ofReal (∏ i, g i (x i)) := by
    rw [← withDensity_mul _ (hP f hf).ennreal_ofReal (hP g hgm).ennreal_ofReal]
    congr 1
    funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => (h i _).le),
      ← Finset.prod_mul_distrib]
  rw [e5] at e4
  have e6 := congrArg (fun m => m.withDensity fun x : ∀ i, X i =>
    ENNReal.ofReal (∏ i, g i (x i))⁻¹) e4
  have h0 (x : ∀ i, X i) : 0 < ∏ i, g i (x i) := Finset.prod_pos fun i _ => hg0 i _
  simp only [hom_qhn_density_cancel _ (hP g hgm) h0] at e6
  exact e6

/-- Scalars on the factors of a finite product. -/
theorem hom_qhn_pi_smul (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] (a : ι → ℝ≥0) :
    (Measure.pi fun i => (a i : ℝ≥0∞) • μ i) = ((∏ i, a i : ℝ≥0) : ℝ≥0∞) • Measure.pi μ := by
  haveI (i : ι) : SigmaFinite ((a i : ℝ≥0∞) • μ i) :=
    inferInstanceAs (SigmaFinite (a i • μ i))
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib,
    ENNReal.coe_finset_prod]

/-- The product of two finite products of measures is the finite product of the products. -/
theorem hom_qhn_pi_prod {X' : ι → Type*} [∀ i, MeasurableSpace (X' i)] (μ : ∀ i, Measure (X i))
    (ν : ∀ i, Measure (X' i)) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    ((Measure.pi μ).prod (Measure.pi ν)).map (fun p i => (p.1 i, p.2 i)) =
      Measure.pi fun i => (μ i).prod (ν i) := by
  refine (Measure.pi_eq_generateFrom
    (C := fun i => image2 (fun (s : Set (X i)) (t : Set (X' i)) => s ×ˢ t)
      {s | MeasurableSet s} {t | MeasurableSet t}) (fun i => generateFrom_prod)
    (fun i => isPiSystem_prod)
    (fun i => (μ i).toFiniteSpanningSetsIn.prod (ν i).toFiniteSpanningSetsIn) fun s hs => ?_).symm
  choose a ha b hb hab using hs
  have h1 : Measurable fun (p : (∀ i, X i) × ∀ i, X' i) i => (p.1 i, p.2 i) :=
    measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have h2 : (fun (p : (∀ i, X i) × ∀ i, X' i) i => (p.1 i, p.2 i)) ⁻¹' univ.pi s =
      univ.pi a ×ˢ univ.pi b := by
    ext p
    simp only [← hab, mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod, forall_and]
  rw [Measure.map_apply h1 (MeasurableSet.univ_pi fun i => hab i ▸ (ha i).prod (hb i)), h2,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← hab i, Measure.prod_prod]

/-- Scalars on the two factors of a product measure. -/
theorem hom_qhn_prod_smul {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X'] (a b : ℝ≥0)
    (P : Measure X) (Q : Measure X') [SigmaFinite P] [SigmaFinite Q] :
    ((a : ℝ≥0∞) • P).prod ((b : ℝ≥0∞) • Q) = ((a * b : ℝ≥0) : ℝ≥0∞) • P.prod Q := by
  haveI : SigmaFinite ((a : ℝ≥0∞) • P) := inferInstanceAs (SigmaFinite (a • P))
  haveI : SigmaFinite ((b : ℝ≥0∞) • Q) := inferInstanceAs (SigmaFinite (b • Q))
  refine Measure.prod_eq fun s t _ _ => ?_
  rw [Measure.smul_apply, Measure.prod_prod, Measure.smul_apply, Measure.smul_apply]
  simp only [smul_eq_mul, ENNReal.coe_mul]
  ring

end FinitePi

/-! ### Restricted products with a convergent product of masses -/

section Restricted

variable {I : Type*} {Y : I → Type*} [∀ v, MeasurableSpace (Y v)]

open Classical in
/-- The masses ν_v(S_v) at the places outside T, and 1 at the places of T. -/
noncomputable def homQhnTail (S : ∀ v, Set (Y v)) (ν : ∀ v, Measure (Y v)) (T : Finset I) (v : I) :
    ℝ≥0 := if v ∈ T then 1 else (ν v (S v)).toNNReal

/-- M is the restricted product of the measures ν_v with respect to the sets S_v. The masses
ν_v(S_v) outside the finite set T₀ are finite and not zero, and their product converges. For every
finite T ⊇ T₀ the families that are integral outside T have the measure
∏_{v ∉ T} ν_v(S_v) · ∏_{v ∈ T} ν_v in the components at T. `HomRmjProduct` is the case of masses
one. -/
structure HomQhnProduct (S : ∀ v, Set (Y v)) (ν : ∀ v, Measure (Y v)) (T₀ : Finset I)
    (M : Measure (HomRmjSpace S)) : Prop where
  mass : ∀ v ∉ T₀, ν v (S v) ≠ 0 ∧ ν v (S v) ≠ ∞
  multipliable : Multipliable (homQhnTail S ν T₀)
  stage : ∀ T, T₀ ⊆ T → (M.restrict (homRmjStage S T)).map (homRmjProj S T) =
    ((∏' v, homQhnTail S ν T v : ℝ≥0) : ℝ≥0∞) • Measure.pi fun v : T => ν v

variable {S : ∀ v, Set (Y v)} {ν : ∀ v, Measure (Y v)} {T₀ : Finset I}

open Classical in
/-- Enlarging T removes finitely many factors. -/
theorem hom_qhn_tail (hm : ∀ v ∉ T₀, ν v (S v) ≠ 0 ∧ ν v (S v) ≠ ∞)
    (h : Multipliable (homQhnTail S ν T₀)) {T : Finset I} (hT : T₀ ⊆ T) :
    Multipliable (homQhnTail S ν T) ∧ ∏' v, homQhnTail S ν T₀ v =
      (∏' v, homQhnTail S ν T v) * ∏ v ∈ T \ T₀, (ν v (S v)).toNNReal := by
  let g : I → ℝ≥0 := fun v => if v ∈ T \ T₀ then (ν v (S v)).toNNReal else 1
  have hg0 (v : I) : g v ≠ 0 := by
    simp only [g]
    split_ifs with h1
    · have h2 := hm v (Finset.mem_sdiff.mp h1).2
      exact (ENNReal.toNNReal_pos h2.1 h2.2).ne'
    · exact one_ne_zero
  have h1 : homQhnTail S ν T₀ = fun v => homQhnTail S ν T v * g v := by
    funext v
    by_cases h2 : v ∈ T₀
    · simp [homQhnTail, g, h2, hT h2]
    · by_cases h3 : v ∈ T <;> simp [homQhnTail, g, h2, h3]
  have hg : HasProd g (∏ v ∈ T \ T₀, (ν v (S v)).toNNReal) := by
    have h2 := hasProd_prod_of_ne_finset_one (f := g) (s := T \ T₀) fun v hv => if_neg hv
    rwa [Finset.prod_congr rfl fun v hv => show g v = (ν v (S v)).toNNReal from if_pos hv] at h2
  have hg' : Multipliable fun v => (g v)⁻¹ :=
    ⟨_, hasProd_prod_of_ne_finset_one (s := T \ T₀) fun v hv => by
      simp only [g, if_neg hv, inv_one]⟩
  have h2 : Multipliable (homQhnTail S ν T) := by
    refine (h.mul hg').congr fun v => ?_
    rw [h1]
    simp only [mul_assoc, mul_inv_cancel₀ (hg0 v), mul_one]
  exact ⟨h2, by rw [h1]; exact (h2.hasProd.mul hg).tprod_eq⟩

variable [Countable I]

/-- A function on the restricted product is measurable if it is given on each stage by a measurable
function. -/
theorem hom_qhn_glue {β : Type*} [MeasurableSpace β] (hS : ∀ v, MeasurableSet (S v)) (T₀ : Finset I)
    {J : HomRmjSpace S → β} {j : Finset I → HomRmjSpace S → β} (hj : ∀ T, Measurable (j T))
    (h : ∀ T, T₀ ⊆ T → ∀ y ∈ homRmjStage S T, J y = j T y) : Measurable J := by
  intro B hB
  have h1 : J ⁻¹' B = ⋃ T : {T : Finset I // T₀ ⊆ T}, homRmjStage S T.1 ∩ j T.1 ⁻¹' B := by
    ext y
    simp only [mem_preimage, mem_iUnion, mem_inter_iff]
    constructor
    · intro hy
      obtain ⟨T, h1, h2⟩ := hom_rmj_stage_cover y T₀
      exact ⟨⟨T, h1⟩, h2, by rwa [← h T h1 y h2]⟩
    · rintro ⟨⟨T, h1⟩, h2, h3⟩
      rwa [h T h1 y h2]
  rw [h1]
  exact MeasurableSet.iUnion fun T => (hom_rmj_stage_measurable hS T.1).inter (hj T.1 hB)

/-- A density that depends on the components at T only, on the families integral outside T. -/
theorem hom_qhn_stage_density (hS : ∀ v, MeasurableSet (S v)) {T : Finset I}
    (M : Measure (HomRmjSpace S)) {J : HomRmjSpace S → ℝ} {j : (∀ v : T, Y v) → ℝ}
    (hj : Measurable j) (h : ∀ y ∈ homRmjStage S T, J y = j (homRmjProj S T y)) :
    ((M.withDensity fun y => ENNReal.ofReal (J y)).restrict (homRmjStage S T)).map
        (homRmjProj S T) =
      ((M.restrict (homRmjStage S T)).map (homRmjProj S T)).withDensity
        fun y => ENNReal.ofReal (j y) := by
  have hst := hom_rmj_stage_measurable hS T
  rw [← hom_rhd_map_density _ (hom_rmj_proj_measurable T) hj.ennreal_ofReal,
    restrict_withDensity hst]
  congr 1
  refine withDensity_congr_ae ((ae_restrict_mem hst).mono fun y hy => ?_)
  beta_reduce
  rw [h y hy]

open Classical in
/-- The weights that reduce the general case to finite measures of mass one on S_v, and the function
∏_v W_v(y_v) ν_v(S_v) on the restricted product. -/
theorem hom_qhn_weights [∀ v, SigmaFinite (ν v)] (hS : ∀ v, MeasurableSet (S v))
    (hm : ∀ v ∉ T₀, ν v (S v) ≠ 0 ∧ ν v (S v) ≠ ∞) :
    ∃ (W : ∀ v, Y v → ℝ) (E : HomRmjSpace S → ℝ), (∀ v, Measurable (W v)) ∧
      (∀ v y, 0 < W v y) ∧ (∀ v, Integrable (W v) (ν v)) ∧
      (∀ v ∉ T₀, ((ν v).withDensity fun y => ENNReal.ofReal (W v y)) (S v) = 1) ∧
      Measurable E ∧ (∀ y, 0 < E y) ∧ ∀ T, T₀ ⊆ T → ∀ y ∈ homRmjStage S T,
        E y = (∏ v : T, W v (homRmjProj S T y v)) * ∏ v ∈ T \ T₀, (ν v (S v)).toReal := by
  choose g hg1 hg2 hg3 using fun v => exists_pos_lintegral_lt_of_sigmaFinite (ν v) one_ne_zero
  have hm0 (v : I) (hv : v ∉ T₀) : 0 < (ν v (S v)).toReal :=
    ENNReal.toReal_pos (hm v hv).1 (hm v hv).2
  let W : ∀ v, Y v → ℝ := fun v y => if v ∉ T₀ ∧ y ∈ S v then (ν v (S v)).toReal⁻¹ else g v y
  have hW (v : I) : Measurable (W v) := by
    by_cases hv : v ∈ T₀
    · have : W v = fun y => (g v y : ℝ) := funext fun y => if_neg fun h => h.1 hv
      rw [this]
      exact (hg2 v).coe_nnreal_real
    · have : W v = fun y => if y ∈ S v then (ν v (S v)).toReal⁻¹ else (g v y : ℝ) :=
        funext fun y => by simp [W, hv]
      rw [this]
      exact Measurable.ite (hS v) measurable_const (hg2 v).coe_nnreal_real
  have hW0 (v : I) (y : Y v) : 0 < W v y := by
    simp only [W]
    split_ifs with h
    · exact inv_pos.mpr (hm0 v h.1)
    · exact hg1 v y
  have hgi (v : I) : Integrable (fun y => (g v y : ℝ)) (ν v) := by
    refine ⟨(hg2 v).coe_nnreal_real.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => (g v y).coe_nonneg)]
    simp only [ENNReal.ofReal_coe_nnreal]
    exact (hg3 v).trans ENNReal.one_lt_top
  have hWi (v : I) : Integrable (W v) (ν v) := by
    by_cases hv : v ∈ T₀
    · have : W v = fun y => (g v y : ℝ) := funext fun y => if_neg fun h => h.1 hv
      rw [this]
      exact hgi v
    · have h1 : Integrable ((S v).indicator fun _ => (ν v (S v)).toReal⁻¹) (ν v) :=
        (integrable_indicator_iff (hS v)).mpr (integrableOn_const.mpr
          (Or.inr (hm v hv).2.lt_top))
      refine (h1.add (hgi v)).mono' (hW v).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (hW0 v y).le, Pi.add_apply]
      have h2 := (hg1 v y)
      have h3 := inv_pos.mpr (hm0 v hv)
      by_cases hy : y ∈ S v
      · simp [W, hv, hy]
      · simp [W, hv, hy]
  let e : ∀ v, Y v → ℝ := fun v y => W v y * if v ∈ T₀ then 1 else (ν v (S v)).toReal
  have he0 (v : I) (y : Y v) : 0 < e v y := by
    refine mul_pos (hW0 v y) ?_
    split_ifs with h
    exacts [one_pos, hm0 v h]
  have he1 (v : I) (hv : v ∉ T₀) (y : Y v) (hy : y ∈ S v) : e v y = 1 := by
    simp only [e, W, hv, hy, not_false_eq_true, and_self, if_true, if_false]
    exact inv_mul_cancel₀ (hm0 v hv).ne'
  have hE (T : Finset I) (hT : T₀ ⊆ T) (y : HomRmjSpace S) (hy : y ∈ homRmjStage S T) :
      ∏ᶠ v, e v (y.1 v) = ∏ v ∈ T, e v (y.1 v) :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      refine Classical.byContradiction fun h1 => ?_
      exact hv (he1 v (fun h2 => h1 (hT h2)) _ (hy v h1))
  refine ⟨W, fun y => ∏ᶠ v, e v (y.1 v), hW, hW0, hWi, fun v hv => ?_, ?_, fun y => ?_,
    fun T hT y hy => ?_⟩
  · rw [withDensity_apply _ (hS v), setLIntegral_congr_fun (hS v)
      (g := fun _ => ENNReal.ofReal (ν v (S v)).toReal⁻¹) (Eventually.of_forall fun y hy => by
        simp only [W, hv, hy, not_false_eq_true, and_self, if_true]), setLIntegral_const,
      ENNReal.ofReal_inv_of_pos (hm0 v hv), ENNReal.ofReal_toReal (hm v hv).2,
      ENNReal.inv_mul_cancel (hm v hv).1 (hm v hv).2]
  · refine hom_qhn_glue hS T₀ (j := fun T y => ∏ v ∈ T, e v (y.1 v)) (fun T => ?_) hE
    exact Finset.measurable_prod _ fun v _ => ((hW v).mul_const _).comp
      ((measurable_pi_apply v).comp measurable_subtype_coe)
  · obtain ⟨T, h1, h2⟩ := hom_rmj_stage_cover y T₀
    beta_reduce
    rw [hE T h1 y h2]
    exact Finset.prod_pos fun v _ => he0 v _
  · beta_reduce
    rw [hE T hT y hy]
    simp only [e, Finset.prod_mul_distrib]
    congr 1
    · exact (Finset.prod_coe_sort T fun v => W v (y.1 v)).symm
    · rw [← Finset.sdiff_union_of_subset hT, Finset.prod_union Finset.sdiff_disjoint]
      rw [Finset.prod_congr rfl fun v hv => if_neg (Finset.mem_sdiff.mp hv).2,
        Finset.prod_congr (s₁ := T₀) rfl fun v hv => if_pos hv, Finset.prod_const_one, mul_one,
        Finset.sdiff_union_of_subset hT]

variable [∀ v, SigmaFinite (ν v)]

open Classical in
/-- The data of `hom_qhn_weights` turn a restricted product measure of the ν_v into one of finite
measures. -/
theorem hom_qhn_reduce (hS : ∀ v, MeasurableSet (S v)) {W : ∀ v, Y v → ℝ}
    {E : HomRmjSpace S → ℝ} (hW : ∀ v, Measurable (W v)) (hW0 : ∀ v y, 0 < W v y)
    {T : Finset I} (hE : ∀ y ∈ homRmjStage S T,
      E y = (∏ v : T, W v (homRmjProj S T y v)) * ∏ v ∈ T \ T₀, (ν v (S v)).toReal)
    {M : Measure (HomRmjSpace S)} {a : ℝ≥0}
    (hM : (M.restrict (homRmjStage S T)).map (homRmjProj S T) =
      (a : ℝ≥0∞) • Measure.pi fun v : T => ν v) :
    ((M.withDensity fun y => ENNReal.ofReal (E y)).restrict (homRmjStage S T)).map
        (homRmjProj S T) = ((a * ∏ v ∈ T \ T₀, (ν v (S v)).toNNReal : ℝ≥0) : ℝ≥0∞) •
      Measure.pi fun v : T => (ν v).withDensity fun y => ENNReal.ofReal (W v y) := by
  have h1 : Measurable fun y : ∀ v : T, Y v => ∏ v : T, W v (y v) :=
    Finset.measurable_prod _ fun v _ => (hW v).comp (measurable_pi_apply v)
  rw [hom_qhn_stage_density hS M (h1.mul_const _) hE, hM, withDensity_smul_measure,
    hom_qhn_pi_density (fun v : T => ν v) (fun v => hW v) fun v => hW0 v]
  have h2 : (fun y : ∀ v : T, Y v => ENNReal.ofReal ((∏ v : T, W v (y v)) *
      ∏ v ∈ T \ T₀, (ν v (S v)).toReal)) =
        ((∏ v ∈ T \ T₀, (ν v (S v)).toNNReal : ℝ≥0) : ℝ≥0∞) •
          fun y => ENNReal.ofReal (∏ v : T, W v (y v)) := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ENNReal.ofReal_mul
      (Finset.prod_nonneg fun v _ => ENNReal.toReal_nonneg)]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_prod]
    rfl
  rw [h2, withDensity_smul _ h1.ennreal_ofReal, smul_smul, ENNReal.coe_mul]

/-- **Existence** of the restricted product measure with a convergent product of masses. -/
theorem hom_qhn_exists (hS : ∀ v, MeasurableSet (S v))
    (hm : ∀ v ∉ T₀, ν v (S v) ≠ 0 ∧ ν v (S v) ≠ ∞) (hc : Multipliable (homQhnTail S ν T₀)) :
    ∃ M, HomQhnProduct S ν T₀ M := by
  classical
  obtain ⟨W, E, hW, hW0, hWi, hW1, hEm, hE0, hE⟩ := hom_qhn_weights hS hm
  let ν' : ∀ v, Measure (Y v) := fun v => (ν v).withDensity fun y => ENNReal.ofReal (W v y)
  haveI (v : I) : IsFiniteMeasure (ν' v) := by
    refine isFiniteMeasure_withDensity ?_
    exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => (hW0 v y).le)).mp
      (hWi v).2).ne
  obtain ⟨M', hM'⟩ := hom_rmj_exists (ν := ν') hS
    (T₀.finite_toSet.subset fun v hv => by
      by_contra h
      exact hv (hW1 v h) : ∀ᶠ v in cofinite, ν' v (S v) = 1)
  let C : ℝ≥0 := ∏' v, homQhnTail S ν T₀ v
  refine ⟨(C : ℝ≥0∞) • M'.withDensity fun y => ENNReal.ofReal (E y)⁻¹, hm, hc, fun T hT => ?_⟩
  have h1 := hM' T fun v hv => hW1 v fun h => hv (hT h)
  let P : ℝ := ∏ v ∈ T \ T₀, (ν v (S v)).toReal
  have hP : 0 < P := Finset.prod_pos fun v hv =>
    have h := hm v (Finset.mem_sdiff.mp hv).2
    ENNReal.toReal_pos h.1 h.2
  have h4 : Measurable fun y : ∀ v : T, Y v => ∏ v : T, W v (y v) :=
    Finset.measurable_prod _ fun v _ => (hW v).comp (measurable_pi_apply v)
  have h2 : Measurable fun y : ∀ v : T, Y v => ((∏ v : T, W v (y v)) * P)⁻¹ :=
    (h4.mul_const _).inv
  rw [Measure.restrict_smul, Measure.map_smul,
    hom_qhn_stage_density hS M' h2 fun y hy => by rw [hE T hT y hy], h1]
  have h3 : (fun y : ∀ v : T, Y v => ENNReal.ofReal ((∏ v : T, W v (y v)) * P)⁻¹) =
      ENNReal.ofReal P⁻¹ • fun y => ENNReal.ofReal (∏ v : T, W v (y v))⁻¹ := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, mul_inv, mul_comm, ENNReal.ofReal_mul (inv_pos.mpr hP).le]
  rw [h3, withDensity_smul _ h4.inv.ennreal_ofReal,
    hom_qhn_pi_density (fun v : T => ν v) (fun v => hW v) fun v => hW0 v,
    hom_qhn_density_cancel _ h4 fun y => Finset.prod_pos fun v _ => hW0 _ _, smul_smul]
  congr 1
  have h5 : P = ((∏ v ∈ T \ T₀, (ν v (S v)).toNNReal : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_prod]; rfl
  have h6 : (∏ v ∈ T \ T₀, (ν v (S v)).toNNReal) ≠ 0 := fun h => hP.ne' (by rw [h5, h]; rfl)
  rw [h5, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal, ← ENNReal.coe_mul]
  congr 1
  show (∏' v, homQhnTail S ν T₀ v) * _ = _
  rw [(hom_qhn_tail hm hc hT).2, mul_assoc, mul_inv_cancel₀ h6, mul_one]

/-- A restricted product measure is σ-finite. -/
theorem hom_qhn_sigmaFinite (hS : ∀ v, MeasurableSet (S v)) {M : Measure (HomRmjSpace S)}
    (hM : HomQhnProduct S ν T₀ M) : SigmaFinite M := by
  classical
  obtain ⟨W, E, hW, hW0, hWi, hW1, hEm, hE0, hE⟩ := hom_qhn_weights hS hM.mass
  haveI (v : I) : IsFiniteMeasure ((ν v).withDensity fun y => ENNReal.ofReal (W v y)) := by
    refine isFiniteMeasure_withDensity ?_
    exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => (hW0 v y).le)).mp
      (hWi v).2).ne
  haveI : SigmaFinite (M.withDensity fun y => ENNReal.ofReal (E y)) := by
    refine Measure.sigmaFinite_of_countable
      (S := range fun T : {T : Finset I // T₀ ⊆ T} => homRmjStage S T.1) (countable_range _) ?_ ?_
    · rintro _ ⟨⟨T, hT⟩, rfl⟩
      have h1 := congrArg (fun m => m univ)
        (hom_qhn_reduce hS hW hW0 (hE T hT) (hM.stage T hT))
      simp only [Measure.map_apply (hom_rmj_proj_measurable T) MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at h1
      show _ < ∞
      rw [h1]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
    · refine eq_univ_of_forall fun y => ?_
      obtain ⟨T, h1, h2⟩ := hom_rmj_stage_cover y T₀
      exact ⟨_, ⟨⟨T, h1⟩, rfl⟩, h2⟩
  rw [← hom_qhn_density_cancel M hEm hE0]
  exact SigmaFinite.withDensity_ofReal _

/-- **Uniqueness** of the restricted product measure. The set T₀ may be different. -/
theorem hom_qhn_unique (hS : ∀ v, MeasurableSet (S v)) {T₁ : Finset I}
    {M M' : Measure (HomRmjSpace S)} (hM : HomQhnProduct S ν T₀ M)
    (hM' : HomQhnProduct S ν T₁ M') : M = M' := by
  classical
  obtain ⟨W, E, hW, hW0, hWi, hW1, hEm, hE0, hE⟩ := hom_qhn_weights hS hM.mass
  haveI (v : I) : IsFiniteMeasure ((ν v).withDensity fun y => ENNReal.ofReal (W v y)) := by
    refine isFiniteMeasure_withDensity ?_
    exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y => (hW0 v y).le)).mp
      (hWi v).2).ne
  have h0 : (M.withDensity fun y => ENNReal.ofReal (E y)) =
      M'.withDensity fun y => ENNReal.ofReal (E y) := by
    refine hom_rmj_ext hS (T₀ ∪ T₁) (fun T hT => ?_) fun T hT => ?_
    · have hT0 := Finset.union_subset_left hT
      have h1 := congrArg (fun m => m univ)
        (hom_qhn_reduce hS hW hW0 (hE T hT0) (hM.stage T hT0))
      simp only [Measure.map_apply (hom_rmj_proj_measurable T) MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at h1
      rw [h1]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)
    · have hT0 := Finset.union_subset_left hT
      have hT1 := Finset.union_subset_right hT
      rw [hom_qhn_reduce hS hW hW0 (hE T hT0) (hM.stage T hT0),
        hom_qhn_reduce hS hW hW0 (hE T hT0) (hM'.stage T hT1)]
  rw [← hom_qhn_density_cancel M hEm hE0, h0, hom_qhn_density_cancel M' hEm hE0]

omit [Countable I] in
/-- The constants of two restricted product measures. If ν_v is replaced by a_v ν_v, and ∏ a_v
converges, then M is replaced by (∏ a_v) M. -/
theorem hom_qhn_scale {M : Measure (HomRmjSpace S)} (hM : HomQhnProduct S ν T₀ M) {a : I → ℝ≥0}
    (ha0 : ∀ v, a v ≠ 0) (ha : Multipliable a) :
    HomQhnProduct S (fun v => (a v : ℝ≥0∞) • ν v) T₀ (((∏' v, a v : ℝ≥0) : ℝ≥0∞) • M) := by
  classical
  have hm (v : I) (hv : v ∉ T₀) : ((a v : ℝ≥0∞) • ν v) (S v) ≠ 0 ∧
      ((a v : ℝ≥0∞) • ν v) (S v) ≠ ∞ := by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ⟨mul_ne_zero (ENNReal.coe_ne_zero.mpr (ha0 v)) (hM.mass v hv).1,
      ENNReal.mul_ne_top ENNReal.coe_ne_top (hM.mass v hv).2⟩
  have h1 (T : Finset I) : Multipliable (fun v => if v ∈ T then 1 else a v) ∧
      ∏' v, a v = (∏' v, if v ∈ T then 1 else a v) * ∏ v ∈ T, a v := by
    let g : I → ℝ≥0 := fun v => if v ∈ T then a v else 1
    have hg : HasProd g (∏ v ∈ T, a v) := by
      have h2 := hasProd_prod_of_ne_finset_one (f := g) (s := T) fun v hv => if_neg hv
      rwa [Finset.prod_congr rfl fun v hv => show g v = a v from if_pos hv] at h2
    have hg' : Multipliable fun v => (g v)⁻¹ :=
      ⟨_, hasProd_prod_of_ne_finset_one (s := T) fun v hv => by simp only [g, if_neg hv, inv_one]⟩
    have h3 : Multipliable (fun v => if v ∈ T then 1 else a v) := by
      refine (ha.mul hg').congr fun v => ?_
      by_cases h : v ∈ T <;> simp [g, h, ha0 v]
    refine ⟨h3, ?_⟩
    rw [← (h3.hasProd.mul hg).tprod_eq]
    exact tprod_congr fun v => by by_cases h : v ∈ T <;> simp [g, h]
  have h2 (T : Finset I) : homQhnTail S (fun v => (a v : ℝ≥0∞) • ν v) T =
      fun v => (if v ∈ T then 1 else a v) * homQhnTail S ν T v := by
    funext v
    by_cases h : v ∈ T
    · simp [homQhnTail, h]
    · simp [homQhnTail, h, ENNReal.toNNReal_mul]
  refine ⟨hm, ?_, fun T hT => ?_⟩
  · rw [h2]; exact (h1 T₀).1.mul hM.multipliable
  · have h3 := (hom_qhn_tail hM.mass hM.multipliable hT).1
    rw [Measure.restrict_smul, Measure.map_smul, hM.stage T hT, smul_smul, h2,
      (h1 T).1.tprod_mul h3, hom_qhn_pi_smul (fun v : T => ν v) fun v => a v, smul_smul,
      ← ENNReal.coe_mul, ← ENNReal.coe_mul, (h1 T).2, Finset.prod_coe_sort T fun v => a v]
    congr 2
    ring

omit [Countable I] [∀ v, SigmaFinite (ν v)] in
/-- A restricted product measure of masses one, in the sense of `HomRmjProduct`. -/
theorem hom_qhn_of_rmj {M : Measure (HomRmjSpace S)} (hM : HomRmjProduct S ν M)
    (h : ∀ v ∉ T₀, ν v (S v) = 1) : HomQhnProduct S ν T₀ M := by
  classical
  have h1 (T : Finset I) (hT : T₀ ⊆ T) : homQhnTail S ν T = fun _ => 1 := by
    funext v
    by_cases hv : v ∈ T
    · simp [homQhnTail, hv]
    · simp [homQhnTail, hv, h v fun h2 => hv (hT h2)]
  refine ⟨fun v hv => by simp [h v hv], ?_, fun T hT => ?_⟩
  · rw [h1 T₀ subset_rfl]; exact multipliable_one
  · rw [h1 T hT, tprod_one, ENNReal.coe_one, one_smul]
    exact hM T fun v hv => h v fun h2 => hv (hT h2)

/-- A map that is given at each place by a measure preserving map, and preserves S_v at almost all
places, preserves the restricted product measure. -/
theorem hom_qhn_product_map (hS : ∀ v, MeasurableSet (S v)) {M : Measure (HomRmjSpace S)}
    (hM : HomQhnProduct S ν T₀ M) {τ : HomRmjSpace S → HomRmjSpace S} (hτ : Measurable τ)
    {t : ∀ v, Y v → Y v} (ht : ∀ v, MeasurePreserving (t v) (ν v) (ν v))
    (hτt : ∀ y v, (τ y).1 v = t v (y.1 v)) (T₁ : Finset I)
    (h1 : ∀ v ∉ T₁, ∀ y, t v y ∈ S v ↔ y ∈ S v) : M.map τ = M := by
  classical
  refine hom_qhn_unique (T₀ := T₀ ∪ T₁) hS ⟨fun v hv => hM.mass v fun h =>
    hv (Finset.mem_union_left _ h), (hom_qhn_tail hM.mass hM.multipliable
      Finset.subset_union_left).1, fun T hT => ?_⟩ hM
  have hT0 := Finset.union_subset_left hT
  have hT1 := Finset.union_subset_right hT
  have hst := hom_rmj_stage_measurable hS T
  have hpr := hom_rmj_proj_measurable (S := S) T
  have h2 : τ ⁻¹' homRmjStage S T = homRmjStage S T := by
    ext y
    have h3 (v : I) (hv : v ∉ T) : (τ y).1 v ∈ S v ↔ y.1 v ∈ S v := by
      rw [hτt]; exact h1 v (fun h => hv (hT1 h)) _
    exact ⟨fun h v hv => (h3 v hv).mp (h v hv), fun h v hv => (h3 v hv).mpr (h v hv)⟩
  have h3 : homRmjProj S T ∘ τ = (fun (y : ∀ v : T, Y v) (v : T) => t v (y v)) ∘ homRmjProj S T :=
    funext fun y => funext fun v => hτt y v
  have h4 : MeasurePreserving (fun (y : ∀ v : T, Y v) (v : T) => t v (y v))
      (Measure.pi fun v : T => ν v) (Measure.pi fun v : T => ν v) :=
    measurePreserving_pi _ _ fun v : T => ht v
  rw [Measure.restrict_map hτ hst, h2, Measure.map_map hpr hτ, h3,
    ← Measure.map_map h4.measurable hpr, hM.stage T hT0, Measure.map_smul, h4.map_eq]

/-- The measure of a box. -/
theorem hom_qhn_box {M : Measure (HomRmjSpace S)}
    (hM : HomQhnProduct S ν T₀ M) {T : Finset I} (hT : T₀ ⊆ T) {B : ∀ v, Set (Y v)}
    (hB : ∀ v, MeasurableSet (B v)) :
    M {y | (∀ v ∈ T, y.1 v ∈ B v) ∧ ∀ v ∉ T, y.1 v ∈ S v} =
      ((∏' v, homQhnTail S ν T v : ℝ≥0) : ℝ≥0∞) * ∏ v ∈ T, ν v (B v) := by
  have hpr := hom_rmj_proj_measurable (S := S) T
  have hBm : MeasurableSet (univ.pi fun v : T => B v) := MeasurableSet.univ_pi fun v => hB v
  have h1 := congrArg (fun m => m (univ.pi fun v : T => B v)) (hM.stage T hT)
  simp only [Measure.map_apply hpr hBm, Measure.restrict_apply (hpr hBm), Measure.smul_apply,
    smul_eq_mul, Measure.pi_pi] at h1
  rw [Finset.prod_coe_sort T fun v => ν v (B v)] at h1
  rw [← h1]
  congr 1
  ext y
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨fun v _ => h2 v v.2, h3⟩
  · rintro ⟨h2, h3⟩
    exact ⟨fun v hv => h2 ⟨v, hv⟩ (mem_univ _), h3⟩

end Restricted



/-! ### The measure on the kernel of the logarithm -/

section Kernel

variable {H : Type*} [CommGroup H] [MeasurableSpace H] (L : H →* Multiplicative ℝ) {d : ℝ → H}

/-- The measure μ on ker(L) given by a Haar measure θ on H and Lebesgue measure on ℝ: the image of θ
on the set 0 ≤ L(h) < 1 under h ↦ h d(L(h))⁻¹. For H = T(𝔸) the kernel is T(𝔸)¹. -/
noncomputable def homQhnKernel (hLd : ∀ a, L (d a) = Multiplicative.ofAdd a) (θ : Measure H) :
    Measure L.ker :=
  (θ.restrict {h | (L h).toAdd ∈ Ico (0 : ℝ) 1}).map
    fun h => ⟨h * (d (L h).toAdd)⁻¹, hom_rhd_kernel_mem L hLd h⟩

variable [MeasurableMul₂ H] [MeasurableInv H] (hL : Measurable fun h => (L h).toAdd)
  (hd : Measurable d) (hLd : ∀ a, L (d a) = Multiplicative.ofAdd a)
  (hda : ∀ a b, d (a + b) = d a * d b) (θ : Measure H) [SigmaFinite θ] [θ.IsMulRightInvariant]

include hL hd in
theorem hom_qhn_kernel_proj_measurable : Measurable fun h : H =>
    (⟨h * (d (L h).toAdd)⁻¹, hom_rhd_kernel_mem L hLd h⟩ : L.ker) :=
  (measurable_id.mul (hd.comp hL).inv).subtype_mk

include hL hd hda in
/-- θ is the product of Lebesgue measure and μ, here for integrals. -/
theorem hom_qhn_kernel_lintegral {f : ℝ × L.ker → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ k, (∫⁻ s : ℝ, f (s, k)) ∂homQhnKernel L hLd θ =
      ∫⁻ h, f ((L h).toAdd, ⟨h * (d (L h).toAdd)⁻¹, hom_rhd_kernel_mem L hLd h⟩) ∂θ := by
  let p : H → L.ker := fun h => ⟨h * (d (L h).toAdd)⁻¹, hom_rhd_kernel_mem L hLd h⟩
  have hp : Measurable p := hom_qhn_kernel_proj_measurable L hL hd hLd
  let l : H → ℝ := fun h => (L h).toAdd
  have hA : MeasurableSet {h | l h ∈ Ico (0 : ℝ) 1} := hL measurableSet_Ico
  let e : ℝ → ℝ≥0∞ := (Ico (0 : ℝ) 1).indicator 1
  have he : Measurable e := measurable_one.indicator measurableSet_Ico
  have hG : Measurable fun k : L.ker => ∫⁻ s, f (s, k) := hf.lintegral_prod_left'
  have h1 : ∫⁻ k, (∫⁻ s : ℝ, f (s, k)) ∂homQhnKernel L hLd θ =
      ∫⁻ h, (∫⁻ s : ℝ, e (l h) * f (s + l h, p h)) ∂θ := by
    rw [homQhnKernel, lintegral_map hG hp, ← lintegral_indicator hA]
    refine lintegral_congr fun h => ?_
    have h2 : Measurable fun s : ℝ => f (s + l h, p h) := by fun_prop
    rw [lintegral_const_mul _ h2, lintegral_add_right_eq_self (fun s => f (s, p h)) (l h)]
    by_cases h3 : l h ∈ Ico (0 : ℝ) 1
    · rw [indicator_of_mem (by exact h3)]
      simp only [e, indicator_of_mem h3, Pi.one_apply, one_mul]
    · rw [indicator_of_not_mem (by exact h3)]
      simp only [e, indicator_of_not_mem h3, zero_mul]
  have h2 : Measurable fun q : H × ℝ => e (l q.1) * f (q.2 + l q.1, p q.1) := by fun_prop
  rw [h1, lintegral_lintegral_swap (f := fun (h : H) (s : ℝ) => e (l h) * f (s + l h, p h))
    h2.aemeasurable]
  have h3 (s : ℝ) : ∫⁻ h, e (l h) * f (s + l h, p h) ∂θ = ∫⁻ h, e (l h - s) * f (l h, p h) ∂θ := by
    rw [← lintegral_mul_right_eq_self _ (d (-s))]
    refine lintegral_congr fun h => ?_
    have h4 : l (h * d (-s)) = l h - s := by
      show (L (h * d (-s))).toAdd = _
      rw [map_mul, hLd, toAdd_mul, toAdd_ofAdd, sub_eq_add_neg]
    have h5 : p (h * d (-s)) = p h := by
      refine Subtype.ext ?_
      show h * d (-s) * (d (l (h * d (-s))))⁻¹ = h * (d (l h))⁻¹
      have h6 : d (l h) = d (l h - s) * d s := by rw [← hda, sub_add_cancel]
      have h7 : d (-s) * d s = 1 := by
        have h8 : d 0 * d 0 = d 0 := by rw [← hda, add_zero]
        rw [← hda, neg_add_cancel]
        exact mul_eq_left.mp h8
      rw [h4, h6, eq_inv_of_mul_eq_one_left h7, mul_inv, mul_assoc, mul_comm (d s)⁻¹]
    rw [h4, h5, show s + (l h - s) = l h by ring]
  simp only [h3]
  have h4 : Measurable fun q : ℝ × H => e (l q.2 - q.1) * f (l q.2, p q.2) := by fun_prop
  rw [lintegral_lintegral_swap (f := fun (s : ℝ) (h : H) => e (l h - s) * f (l h, p h))
    h4.aemeasurable]
  refine lintegral_congr fun h => ?_
  have h5 : Measurable fun s : ℝ => e (l h - s) := by fun_prop
  rw [lintegral_mul_const _ h5, lintegral_sub_left_eq_self e (l h),
    lintegral_indicator_one measurableSet_Ico, Real.volume_Ico]
  simp [l, p]

include hL hd hda in
/-- **The kernel measure.** μ is a σ-finite right invariant measure on ker(L), and θ is the image of
da × μ under (a, k) ↦ k d(a), with da Lebesgue measure. So θ is the measure d_r h of (13.5) formed
with μ and da. -/
theorem hom_qhn_kernel : SigmaFinite (homQhnKernel L hLd θ) ∧
    (homQhnKernel L hLd θ).IsMulRightInvariant ∧
      homRhdStab L volume (homQhnKernel L hLd θ) d = θ := by
  have hp := hom_qhn_kernel_proj_measurable L hL hd hLd
  have hA : MeasurableSet {h | (L h).toAdd ∈ Ico (0 : ℝ) 1} := hL measurableSet_Ico
  haveI := hom_rhd_subgroup_mul L.ker
  have hE : Measurable fun x : ℝ × L.ker => x.2.val * d x.1 := (homRhdKernel L hL hd hLd).measurable
  refine ⟨?_, ⟨fun k₀ => ?_⟩, ?_⟩
  · obtain ⟨g, hg1, hg2, hg3⟩ := exists_pos_lintegral_lt_of_sigmaFinite θ one_ne_zero
    have hf : Measurable fun x : ℝ × L.ker => (g (x.2.val * d x.1) : ℝ≥0∞) :=
      (hg2.comp hE).coe_nnreal_ennreal
    have hG : Measurable fun k : L.ker => ∫⁻ s : ℝ, (g (k.val * d s) : ℝ≥0∞) :=
      hf.lintegral_prod_left'
    have h1 : ∫⁻ k, (∫⁻ s : ℝ, (g (k.val * d s) : ℝ≥0∞)) ∂homQhnKernel L hLd θ < 1 := by
      refine (hom_qhn_kernel_lintegral L hL hd hLd hda θ hf).trans_lt ?_
      simpa only [inv_mul_cancel_right] using hg3
    have h2 (k : L.ker) : 0 < ∫⁻ s : ℝ, (g (k.val * d s) : ℝ≥0∞) := by
      have h4 : Measurable fun s : ℝ => (g (k.val * d s) : ℝ≥0∞) :=
        hf.comp measurable_prodMk_right
      rw [lintegral_pos_iff_support h4]
      have h3 : (Function.support fun s : ℝ => (g (k.val * d s) : ℝ≥0∞)) = univ :=
        eq_univ_of_forall fun s => ENNReal.coe_ne_zero.mpr (hg1 _).ne'
      rw [h3]
      simp
    refine Measure.sigmaFinite_of_countable (S := range fun n : ℕ =>
      {k : L.ker | ((n : ℝ≥0∞) + 1)⁻¹ ≤ ∫⁻ s : ℝ, (g (k.val * d s) : ℝ≥0∞)})
        (countable_range _) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      have h0 : ((n : ℝ≥0∞) + 1)⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr
          (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
      exact (meas_ge_le_lintegral_div hG.aemeasurable h0
        (ENNReal.inv_ne_top.mpr (by simp))).trans_lt
          (ENNReal.div_lt_top (h1.trans ENNReal.one_lt_top).ne h0)
    · refine eq_univ_of_forall fun k => ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (h2 k).ne'
      exact ⟨_, ⟨n, rfl⟩, (ENNReal.inv_le_inv.mpr le_self_add).trans hn.le⟩
  · have h1 : Measurable fun h : H => h * k₀.val := measurable_mul_const _
    have h2 (h : H) : (L (h * k₀.val)).toAdd = (L h).toAdd := by
      rw [map_mul, MonoidHom.mem_ker.mp k₀.2, mul_one]
    have h3 : (fun h : H => h * k₀.val) ⁻¹' {h | (L h).toAdd ∈ Ico (0 : ℝ) 1} =
        {h | (L h).toAdd ∈ Ico (0 : ℝ) 1} := by
      ext h
      simp only [mem_preimage, mem_setOf_eq, h2]
    have h4 : (θ.restrict {h | (L h).toAdd ∈ Ico (0 : ℝ) 1}).map (fun h => h * k₀.val) =
        θ.restrict {h | (L h).toAdd ∈ Ico (0 : ℝ) 1} := by
      conv_lhs => rw [← h3]
      rw [← Measure.restrict_map h1 hA, map_mul_right_eq_self]
    unfold homQhnKernel
    rw [Measure.map_map (measurable_mul_const k₀) hp]
    conv_rhs => rw [← h4, Measure.map_map hp h1]
    congr 1
    funext h
    refine Subtype.ext ?_
    show h * (d (L h).toAdd)⁻¹ * k₀.val = h * k₀.val * (d (L (h * k₀.val)).toAdd)⁻¹
    rw [h2, mul_right_comm]
  · haveI : SFinite (homQhnKernel L hLd θ) := by unfold homQhnKernel; infer_instance
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have h1 : Measurable fun x : ℝ × L.ker => f (x.2.val * d x.1) := hf.comp hE
    rw [homRhdStab, lintegral_map hf hE, lintegral_prod_symm _ h1.aemeasurable,
      hom_qhn_kernel_lintegral L hL hd hLd hda θ h1]
    simp only [inv_mul_cancel_right]

end Kernel

/-! ### Disintegration of a restricted product -/

section Disintegration

variable {I : Type*} [Countable I] {Y X G : I → Type*} [∀ v, MeasurableSpace (Y v)]
  [∀ v, MeasurableSpace (X v)] [∀ v, MeasurableSpace (G v)] {SU : ∀ v, Set (Y v)}
  {ST : ∀ v, Set (X v)} {SG : ∀ v, Set (G v)} {a : ∀ v, Measure (Y v)} {b : ∀ v, Measure (X v)}
  {g : ∀ v, Measure (G v)} [∀ v, SigmaFinite (a v)] [∀ v, SigmaFinite (b v)]
  [∀ v, SigmaFinite (g v)] {T₀ : Finset I}

/-- **From local to global.** At each place let φ_v map a_v × b_v to a measure that becomes g_v
after multiplication by the density w_v. Outside T₀ let the integral points correspond. Then the
restricted products satisfy the same identity, with the density E that is the finite product of the
w_v on each stage. -/
theorem hom_qhn_product_disintegration (hSU : ∀ v, MeasurableSet (SU v))
    (hST : ∀ v, MeasurableSet (ST v)) (hSG : ∀ v, MeasurableSet (SG v)) {φ : ∀ v, Y v × X v → G v}
    (hφ : ∀ v, Measurable (φ v)) [∀ v, SigmaFinite (((a v).prod (b v)).map (φ v))]
    {w : ∀ v, G v → ℝ} (hw : ∀ v, Measurable (w v)) (hw0 : ∀ v x, 0 < w v x)
    (hloc : ∀ v, (((a v).prod (b v)).map (φ v)).withDensity (fun x => ENNReal.ofReal (w v x)) = g v)
    (hsplit : ∀ v ∉ T₀, ∀ p, φ v p ∈ SG v ↔ p.1 ∈ SU v ∧ p.2 ∈ ST v)
    (hmass : ∀ v ∉ T₀, g v (SG v) = a v (SU v) * b v (ST v))
    {Φ : HomRmjSpace SU × HomRmjSpace ST → HomRmjSpace SG} (hΦ : Measurable Φ)
    (hΦv : ∀ p v, (Φ p).1 v = φ v (p.1.1 v, p.2.1 v)) {E : HomRmjSpace SG → ℝ}
    (hE : ∀ T, T₀ ⊆ T → ∀ y : HomRmjSpace SG, (∀ v ∉ T, y.1 v ∈ SG v) → E y = ∏ v : T, w v (y.1 v))
    {MU : Measure (HomRmjSpace SU)} {MT : Measure (HomRmjSpace ST)} {MG : Measure (HomRmjSpace SG)}
    (hU : HomQhnProduct SU a T₀ MU) (hT : HomQhnProduct ST b T₀ MT)
    (hG : HomQhnProduct SG g T₀ MG) :
    MG = ((MU.prod MT).map Φ).withDensity fun y => ENNReal.ofReal (E y) := by
  classical
  haveI := hom_qhn_sigmaFinite hSU hU
  haveI := hom_qhn_sigmaFinite hST hT
  refine hom_qhn_unique hSG hG ⟨hG.mass, hG.multipliable, fun T hT0 => ?_⟩
  have hst : Φ ⁻¹' homRmjStage SG T = homRmjStage SU T ×ˢ homRmjStage ST T := by
    ext p
    have h1 (v : I) (hv : v ∉ T) : (Φ p).1 v ∈ SG v ↔ p.1.1 v ∈ SU v ∧ p.2.1 v ∈ ST v := by
      rw [hΦv]
      exact hsplit v (fun h => hv (hT0 h)) _
    constructor
    · intro h
      exact ⟨fun v hv => ((h1 v hv).mp (h v hv)).1, fun v hv => ((h1 v hv).mp (h v hv)).2⟩
    · rintro ⟨h2, h3⟩ v hv
      exact (h1 v hv).mpr ⟨h2 v hv, h3 v hv⟩
  have hwT : Measurable fun y : ∀ v : T, G v => ∏ v : T, w v (y v) :=
    Finset.measurable_prod _ fun v _ => (hw v).comp (measurable_pi_apply v)
  have hPU := hom_rmj_proj_measurable (S := SU) T
  have hPT := hom_rmj_proj_measurable (S := ST) T
  have hPG := hom_rmj_proj_measurable (S := SG) T
  let zip : (∀ v : T, Y v) × (∀ v : T, X v) → ∀ v : T, Y v × X v := fun p v => (p.1 v, p.2 v)
  have hzip : Measurable zip :=
    measurable_pi_lambda _ fun v => ((measurable_pi_apply v).comp measurable_fst).prodMk
      ((measurable_pi_apply v).comp measurable_snd)
  let φT : (∀ v : T, Y v × X v) → ∀ v : T, G v := fun q v => φ v (q v)
  have hφT : Measurable φT :=
    measurable_pi_lambda _ fun v => (hφ v).comp (measurable_pi_apply v)
  have e1 : homRmjProj SG T ∘ Φ =
      φT ∘ (zip ∘ Prod.map (homRmjProj SU T) (homRmjProj ST T)) :=
    funext fun p => funext fun v => hΦv p v
  have e4 := Measure.map_prod_map (MU.restrict (homRmjStage SU T))
    (MT.restrict (homRmjStage ST T)) hPU hPT
  rw [hU.stage T hT0, hT.stage T hT0] at e4
  have e6 : (∏' v, homQhnTail SU a T v) * (∏' v, homQhnTail ST b T v) =
      ∏' v, homQhnTail SG g T v := by
    rw [← (hom_qhn_tail hU.mass hU.multipliable hT0).1.tprod_mul
      (hom_qhn_tail hT.mass hT.multipliable hT0).1]
    refine tprod_congr fun v => ?_
    by_cases hv : v ∈ T
    · simp [homQhnTail, hv]
    · simp only [homQhnTail, hv, if_false]
      rw [hmass v fun h => hv (hT0 h), ENNReal.toNNReal_mul]
  have e7 : (Measure.pi fun v : T => (a v).prod (b v)).map φT =
      Measure.pi fun v : T => ((a v).prod (b v)).map (φ v) :=
    (measurePreserving_pi _ _ fun v : T => ⟨hφ v, rfl⟩).map_eq
  have e8 : ((Measure.pi fun v : T => a v).prod (Measure.pi fun v : T => b v)).map zip =
      Measure.pi fun v : T => (a v).prod (b v) :=
    hom_qhn_pi_prod (fun v : T => a v) fun v : T => b v
  rw [hom_qhn_stage_density hSG _ hwT fun y hy => hE T hT0 y hy,
    Measure.restrict_map hΦ (hom_rmj_stage_measurable hSG T), hst, ← Measure.prod_restrict,
    Measure.map_map hPG hΦ, e1, ← Measure.map_map hφT (hzip.comp (hPU.prodMap hPT)),
    ← Measure.map_map hzip (hPU.prodMap hPT), ← e4, hom_qhn_prod_smul, Measure.map_smul,
    Measure.map_smul, e8, e7, e6, withDensity_smul_measure,
    ← hom_qhn_pi_density _ (fun v : T => hw v) fun v => hw0 v]
  congr 1
  exact congrArg Measure.pi (funext fun v : T => hloc v)

end Disintegration

/-! ### The adelic quadric -/

section Adelic

open Matrix MulOpposite
open scoped RightActions

variable {I : Type*} (K : I → Type*) [∀ v, NontriviallyNormedField (K v)] [∀ v, ProperSpace (K v)]

/-- The units 𝒪_vˣ of K_v. -/
def homQhnUnits (v : I) : Set (K v)ˣ := {t | homLmjAbs (t : K v) = 1}

/-- The group T(𝔸) of the ideles: families of t_v ∈ K_vˣ with |t_v| = 1 at almost all places. -/
def homQhnIdeles : Subgroup (∀ v, (K v)ˣ) where
  carrier := {t | ∀ᶠ v in cofinite, t v ∈ homQhnUnits K v}
  one_mem' := by
    show ∀ᶠ v in cofinite, (1 : (K v)ˣ) ∈ homQhnUnits K v
    filter_upwards with v
    show homLmjAbs (((1 : (K v)ˣ)) : K v) = 1
    rw [Units.val_one, map_one]
  mul_mem' {s t} hs ht := by
    show ∀ᶠ v in cofinite, _
    filter_upwards [hs, ht] with v h1 h2
    show homLmjAbs ((s v : K v) * (t v : K v)) = 1
    rw [map_mul, show homLmjAbs (s v : K v) = 1 from h1, show homLmjAbs (t v : K v) = 1 from h2,
      one_mul]
  inv_mem' {t} ht := by
    show ∀ᶠ v in cofinite, _
    filter_upwards [ht] with v h1
    show homLmjAbs (((t v)⁻¹ : (K v)ˣ) : K v) = 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, show homLmjAbs (t v : K v) = 1 from h1, inv_one]

/-- The logarithms log |t_v| vanish at almost all places. -/
theorem hom_qhn_log_finite (t : homQhnIdeles K) :
    (Function.support fun v => Real.log (homLmjAbs (t.1 v : K v))).Finite :=
  hom_ohc_log_finite t.2

/-- The homomorphism Log: t ↦ ∑_v log |t_v|, which is the logarithm of the adelic absolute value.
Its kernel is T(𝔸)¹. -/
noncomputable def homQhnLog : homQhnIdeles K →* Multiplicative ℝ where
  toFun t := Multiplicative.ofAdd (∑ᶠ v, Real.log (homLmjAbs (t.1 v : K v)))
  map_one' := by simp
  map_mul' s t := by
    rw [← ofAdd_add, ← finsum_add_distrib (hom_qhn_log_finite K s) (hom_qhn_log_finite K t)]
    congr 1
    refine finsum_congr fun v => ?_
    show Real.log (homLmjAbs ((s.1 v : K v) * (t.1 v : K v))) = _
    rw [map_mul, Real.log_mul (hom_lmj_abs_pos (s.1 v).ne_zero).ne'
      (hom_lmj_abs_pos (t.1 v).ne_zero).ne']

variable {K} {F : Type*} [Field F] (Pl : HomOhcPlaces F K) (hPl : HomRmjModuli Pl)

include hPl in
theorem hom_qhn_places_abs (v : I) : Pl.abs v = homLmjAbs := MonoidWithZeroHom.ext (hPl v)

/-- The embedding of T(𝔸) in SL₂(𝔸), t ↦ diag(t, t⁻¹). -/
def homQhnTorusMap : homQhnIdeles K →* homOhcAdelicGroup Pl :=
  (Pi.monoidHom fun v => (homQohTorus (K v)).comp
    ((Pi.evalMonoidHom _ v).comp (homQhnIdeles K).subtype)).codRestrict _ fun t => by
      show ∀ᶠ v in cofinite, HomOhcIntegral (Pl.abs v) (homQohTorus (K v) (t.1 v)).1
      filter_upwards [t.2] with v h i j
      have h1 : homLmjAbs (t.1 v : K v) = 1 := h
      rw [hom_qhn_places_abs Pl hPl v]
      fin_cases i <;> fin_cases j <;> simp [homQohTorus, h1]

/-- The section y ↦ (σ_v(y_v)) of the orbit map of SL₂(𝔸). -/
noncomputable def homQhnSection (y : HomOhcAdelicQuadric Pl) : homOhcAdelicGroup Pl :=
  ⟨fun v => homQhnLift (y.1 v), by
    show ∀ᶠ v in cofinite, HomOhcIntegral (Pl.abs v) (homQhnLift (y.1 v)).1
    filter_upwards [y.2, Pl.ultra] with v h hu
    rw [hom_qhn_places_abs Pl hPl v] at h hu ⊢
    exact hom_qhn_lift_integral hu h⟩

/-- The orbit map g ↦ z₀·g of SL₂(𝔸). -/
abbrev homQhnAct (g : homOhcAdelicGroup Pl) : HomOhcAdelicQuadric Pl :=
  homQohDiag Pl (homOhcBase F).pt <• g

omit [∀ v, ProperSpace (K v)] in
theorem hom_qhn_act_coord (g : homOhcAdelicGroup Pl) (v : I) :
    (homQhnAct Pl g).1 v = (homOhcBase (K v)).pt <• g.1 v := by
  show homOhcQuadricMap (Pl.emb v) (homOhcBase F).pt <• g.1 v = _
  rw [hom_ohc_base_map]

theorem hom_qhn_section_act (y : HomOhcAdelicQuadric Pl) :
    homQhnAct Pl (homQhnSection Pl hPl y) = y :=
  Subtype.ext (funext fun v => by
    rw [hom_qhn_act_coord]; exact hom_qhn_lift_act (y.1 v))

/-- The exponent h_z(g) = 2u(z₀·g) of (13.5), for the metric of −K_X = 𝒪(2, 2). -/
noncomputable def homQhnExponent (g : homOhcAdelicGroup Pl) : ℝ :=
  2 * homOhcQuadricBoundary Pl (homQhnAct Pl g) ()

/-- The fibers of the orbit map are the cosets of T(𝔸). -/
theorem hom_qhn_adelic_fiber (g g' : homOhcAdelicGroup Pl) :
    homQhnAct Pl g' = homQhnAct Pl g ↔ ∃ t, homQhnTorusMap Pl hPl t * g = g' := by
  constructor
  · intro h
    have h1 (v : I) : ∃ t, homQohTorus (K v) t * g.1 v = g'.1 v := by
      refine (hom_qhn_fiber _ _).mp ?_
      rw [← hom_qhn_act_coord, ← hom_qhn_act_coord, h]
    choose t ht using h1
    have h2 : ∀ᶠ v in cofinite, t v ∈ homQhnUnits K v := by
      have h3 : ∀ᶠ v in cofinite, HomOhcIntegral (Pl.abs v) ((g' * g⁻¹).1 v).1 := (g' * g⁻¹).2
      filter_upwards [h3] with v h4
      have h5 : (g' * g⁻¹).1 v = homQohTorus (K v) (t v) := by
        show g'.1 v * (g.1 v)⁻¹ = _
        rw [← ht v, mul_inv_cancel_right]
      rw [h5, hom_qhn_places_abs Pl hPl v] at h4
      have h6 := hom_lmj_abs_pos (t v).ne_zero
      refine le_antisymm (h4 0 0) ?_
      have h7 : homLmjAbs (((t v)⁻¹ : (K v)ˣ) : K v) ≤ 1 := h4 1 1
      rw [Units.val_inv_eq_inv_val, map_inv₀] at h7
      exact (inv_le_one₀ h6).mp h7
    exact ⟨⟨t, h2⟩, Subtype.ext (funext ht)⟩
  · rintro ⟨t, rfl⟩
    refine Subtype.ext (funext fun v => ?_)
    rw [hom_qhn_act_coord, hom_qhn_act_coord]
    exact hom_qhn_torus_act (t.1 v) (g.1 v)

omit [∀ v, ProperSpace (K v)] in
/-- The exponent is a sum of local terms. -/
theorem hom_qhn_exponent_sum (g : homOhcAdelicGroup Pl) : homQhnExponent Pl g =
    ∑ᶠ v, 2 * Real.log (homOhcMatMax (Pl.abs v) ((homOhcBase (K v)).pt <• g.1 v).1) := by
  have h5 := mul_finsum (fun v => Real.log (homOhcMatMax (Pl.abs v) ((homQhnAct Pl g).1 v).1)) 2
    (hom_ohc_quadric_boundary_finite Pl (homQhnAct Pl g))
  refine h5.trans (finsum_congr fun v => ?_)
  beta_reduce
  rw [hom_qhn_act_coord]

theorem hom_qhn_exponent_torus (t : homQhnIdeles K) (g : homOhcAdelicGroup Pl) :
    homQhnExponent Pl (homQhnTorusMap Pl hPl t * g) = homQhnExponent Pl g := by
  unfold homQhnExponent
  rw [(hom_qhn_adelic_fiber Pl hPl g _).mpr ⟨t, rfl⟩]

variable [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)]

theorem hom_qhn_torus_map_measurable : Measurable (homQhnTorusMap Pl hPl) :=
  (measurable_pi_lambda _ fun v => hom_qhn_torus_measurable.comp
    ((measurable_pi_apply v).comp measurable_subtype_coe)).subtype_mk

theorem hom_qhn_section_measurable : Measurable (homQhnSection Pl hPl) :=
  (measurable_pi_lambda _ fun v => hom_qhn_lift_measurable.comp
    ((measurable_pi_apply v).comp
      (measurable_subtype_coe (p := fun y : ∀ v, HomOhcQuadric (K v) =>
        ∀ᶠ v in cofinite, y v ∈ homRmjIntegral Pl v)))).subtype_mk

theorem hom_qhn_adelic_act_measurable : Measurable (homQhnAct Pl) := by
  have h1 : Measurable fun (g : homOhcAdelicGroup Pl) v => (homQhnAct Pl g).1 v := by
    simp only [hom_qhn_act_coord]
    exact measurable_pi_lambda _ fun v => hom_qhn_act_measurable.comp
      ((measurable_pi_apply v).comp measurable_subtype_coe)
  exact h1.subtype_mk (p := fun y : ∀ v, HomOhcQuadric (K v) =>
    ∀ᶠ v in cofinite, y v ∈ homRmjIntegral Pl v)

omit [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)] in
include hPl in
theorem hom_qhn_group_set (v : I) :
    homRmjUnit Pl v = {g | HomOhcIntegral homLmjAbs g.1} := by
  ext g
  simp only [homRmjUnit, mem_setOf_eq, hom_qhn_places_abs Pl hPl v]

theorem hom_qhn_units_measurable (v : I) : MeasurableSet (homQhnUnits K v) :=
  measurableSet_eq_fun (hom_lmj_abs_measurable.comp
    (hom_qhn_units_embedding (K := K v)).measurable) measurable_const

variable [Countable I]

/-- The torus T(𝔸) is measurably embedded in SL₂(𝔸). -/
theorem hom_qhn_torus_map_embedding : MeasurableEmbedding (homQhnTorusMap Pl hPl) where
  injective s t h := Subtype.ext (funext fun v => hom_qoh_torus_injective
    (congrFun (congrArg Subtype.val h) v))
  measurable := hom_qhn_torus_map_measurable Pl hPl
  measurableSet_image' := by
    intro B hB
    -- every measurable set of T(𝔸) comes from SL₂(𝔸)
    have h1 : @Measurable _ _ (MeasurableSpace.comap (homQhnTorusMap Pl hPl) inferInstance) _
        (fun t : homQhnIdeles K => t) := by
      letI : MeasurableSpace (homQhnIdeles K) :=
        MeasurableSpace.comap (homQhnTorusMap Pl hPl) inferInstance
      have h2 : Measurable (homQhnTorusMap Pl hPl) := comap_measurable _
      refine Measurable.subtype_mk (f := fun t : homQhnIdeles K => t.1)
        (measurable_pi_lambda _ fun v => ?_)
      refine (hom_qhn_units_embedding (K := K v)).measurable_comp_iff.mp ?_
      exact (hom_lmj_entry 0 0).comp ((measurable_pi_apply v).comp
        (measurable_subtype_coe.comp h2))
    obtain ⟨C, hC, hCB⟩ := h1 hB
    have h3 : range (homQhnTorusMap Pl hPl) =
        ⋂ v, {g : homOhcAdelicGroup Pl | (g.1 v).1 0 1 = 0 ∧ (g.1 v).1 1 0 = 0} := by
      ext g
      simp only [mem_iInter, mem_setOf_eq]
      constructor
      · rintro ⟨t, rfl⟩ v
        exact ⟨show (homQohTorus (K v) (t.1 v)).1 0 1 = 0 by simp [homQohTorus],
          show (homQohTorus (K v) (t.1 v)).1 1 0 = 0 by simp [homQohTorus]⟩
      · intro h
        have h4 : homQhnAct Pl g = homQhnAct Pl 1 := Subtype.ext (funext fun v => by
          rw [hom_qhn_act_coord, hom_qhn_act_coord]
          show _ = (homOhcBase (K v)).pt <• (1 : SpecialLinearGroup (Fin 2) (K v))
          rw [(hom_qoh_stabilizer _).mpr (h v), op_one, one_smul])
        obtain ⟨t, ht⟩ := (hom_qhn_adelic_fiber Pl hPl 1 g).mp h4
        exact ⟨t, by rw [← ht, mul_one]⟩
    have h5 : homQhnTorusMap Pl hPl '' B = C ∩ range (homQhnTorusMap Pl hPl) := by
      have h6 : homQhnTorusMap Pl hPl ⁻¹' C = B := hCB
      rw [← h6, image_preimage_eq_inter_range]
    rw [h5, h3]
    refine hC.inter (MeasurableSet.iInter fun v => ?_)
    have h7 (i j : Fin 2) : Measurable fun g : homOhcAdelicGroup Pl => (g.1 v).1 i j :=
      (hom_lmj_entry i j).comp ((measurable_pi_apply v).comp measurable_subtype_coe)
    exact (h7 0 1 (measurableSet_singleton 0)).inter (h7 1 0 (measurableSet_singleton 0))

include hPl in
theorem hom_qhn_exponent_measurable : Measurable (homQhnExponent Pl) := by
  classical
  have hS (v : I) : MeasurableSet (homRmjUnit Pl v) := by
    rw [hom_qhn_group_set Pl hPl v]; exact hom_qhn_group_integral_measurable
  have hf : {v | ¬ ∀ x y, Pl.abs v (x + y) ≤ max (Pl.abs v x) (Pl.abs v y)}.Finite := Pl.ultra
  refine hom_qhn_glue (S := homRmjUnit Pl) hS hf.toFinset (J := homQhnExponent Pl)
    (j := fun T g => ∑ v ∈ T, 2 * Real.log (homRmjMax ((homOhcBase (K v)).pt <• g.1 v)))
    (fun T => Finset.measurable_sum _ fun v _ =>
      ((hom_rmj_max_measurable.comp hom_qhn_act_measurable).log.const_mul 2).comp
        ((measurable_pi_apply v).comp measurable_subtype_coe)) fun T hT g hg => ?_
  have h1 := hom_qhn_exponent_sum Pl g
  simp only [hom_qhn_places_abs Pl hPl] at h1
  refine h1.trans (finsum_eq_sum_of_support_subset _ fun v hv => ?_)
  refine Classical.byContradiction fun h2 => ?_
  have hu : HomQhnUltra (K v) := by
    refine Classical.byContradiction fun h3 => ?_
    refine h2 (hT (hf.mem_toFinset.mpr ?_))
    rw [mem_setOf_eq, hom_qhn_places_abs Pl hPl v]
    exact h3
  have h3 := (hom_qhn_group_set Pl hPl v) ▸ hg v h2
  have h4 := hom_ohc_integral_mul hu hom_lmj_abs_nonneg (hom_ohc_integral_mul hu hom_lmj_abs_nonneg
    (hom_ohc_integral_inv hom_lmj_abs_nonneg h3) (N := (homOhcBase (K v)).pt.1) fun i j => by
      fin_cases i <;> fin_cases j <;> simp [homOhcBase]) h3
  refine hv ?_
  show 2 * Real.log (homOhcMatMax homLmjAbs ((homOhcBase (K v)).pt <• g.1 v).1) = 0
  rw [hom_ohc_matMax_one hu _ h4, Real.log_one, mul_zero]

theorem hom_qhn_log_measurable : Measurable fun t => (homQhnLog K t).toAdd := by
  refine hom_qhn_glue (S := homQhnUnits K) hom_qhn_units_measurable ∅
    (J := fun t => (homQhnLog K t).toAdd)
    (j := fun T t => ∑ v ∈ T, Real.log (homLmjAbs (t.1 v : K v)))
    (fun T => Finset.measurable_sum _ fun v _ => (hom_lmj_abs_measurable.log.comp
      (hom_qhn_units_embedding (K := K v)).measurable).comp
        ((measurable_pi_apply v).comp measurable_subtype_coe)) fun T _ t ht => ?_
  refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
  refine Classical.byContradiction fun h => ?_
  have h1 : homLmjAbs (t.1 v : K v) = 1 := ht v h
  exact hv (by simp only [h1, Real.log_one])

variable {T₀ : Finset I} (hu : ∀ v ∉ T₀, HomQhnUltra (K v)) (μ : ∀ v, Measure (K v))
  [∀ v, (μ v).IsAddHaarMeasure] {c : I → ℝ≥0} (hc : ∀ v, c v ≠ 0)
  {MU : Measure (HomOhcAdelicQuadric Pl)} {MT : Measure (homQhnIdeles K)}
  {MG : Measure (homOhcAdelicGroup Pl)}

include hu hc in
/-- **The disintegration of SL₂(𝔸) over (T\SL₂)(𝔸).** Let MG, MU and MT be the restricted products
of the measures of da ∧ db ∧ dd / b, of c_v⁻¹ ν_v and of c_v d^×t_v, where ν_v is the metric
measure. Then dMG = exp(h_z(g)) dMU(y) dMT(t) in the coordinates g = ι(t) σ(y). The constant is one.
It is derived from the local identity and the uniqueness of restricted product measures. -/
theorem hom_qhn_adelic
    (hU : HomQhnProduct (homRmjIntegral Pl)
      (fun v => (((c v)⁻¹ : ℝ≥0) : ℝ≥0∞) • homRmjQuadric (μ v)) T₀ MU)
    (hT : HomQhnProduct (homQhnUnits K) (fun v => (c v : ℝ≥0∞) • homQhnTorus (μ v)) T₀ MT)
    (hG : HomQhnProduct (homRmjUnit Pl) (fun v => homQhnGroup (μ v)) T₀ MG) :
    MG = ((MU.prod MT).map
      fun p => homQhnTorusMap Pl hPl p.2 * homQhnSection Pl hPl p.1).withDensity fun g =>
        ENNReal.ofReal (Real.exp (homQhnExponent Pl g)) := by
  classical
  have hSG (v : I) : MeasurableSet (homRmjUnit Pl v) := by
    rw [hom_qhn_group_set Pl hPl v]; exact hom_qhn_group_integral_measurable
  have hSU (v : I) : MeasurableSet (homRmjIntegral Pl v) := by
    rw [hom_rmj_integral_set Pl hPl v]; exact hom_rmj_integral_measurable
  have hST := hom_qhn_units_measurable (K := K)
  haveI (v : I) : IsFiniteMeasure ((((c v)⁻¹ : ℝ≥0) : ℝ≥0∞) • homRmjQuadric (μ v)) :=
    (homRmjQuadric (μ v)).smul_finite ENNReal.coe_ne_top
  haveI (v : I) : SigmaFinite ((c v : ℝ≥0∞) • homQhnTorus (μ v)) :=
    inferInstanceAs (SigmaFinite (c v • homQhnTorus (μ v)))
  let Φ : HomOhcAdelicQuadric Pl × homQhnIdeles K → homOhcAdelicGroup Pl :=
    fun p => homQhnTorusMap Pl hPl p.2 * homQhnSection Pl hPl p.1
  have hΦ : Measurable Φ := by
    haveI := hom_rhd_subgroup_mul (homOhcAdelicGroup Pl)
    exact ((hom_qhn_torus_map_measurable Pl hPl).comp measurable_snd).mul
      ((hom_qhn_section_measurable Pl hPl).comp measurable_fst)
  let φ : ∀ v, HomOhcQuadric (K v) × (K v)ˣ → SpecialLinearGroup (Fin 2) (K v) :=
    fun v p => homQohTorus (K v) p.2 * homQhnLift p.1
  have hφ (v : I) : Measurable (φ v) := (hom_qhn_torus_measurable.comp measurable_snd).mul
    (hom_qhn_lift_measurable.comp measurable_fst)
  have hΦv (p) (v : I) : (Φ p).1 v = φ v (p.1.1 v, p.2.1 v) := rfl
  let w : ∀ v, SpecialLinearGroup (Fin 2) (K v) → ℝ := fun v g =>
    Real.exp (2 * Real.log (homRmjMax ((homOhcBase (K v)).pt <• g)))
  have hw (v : I) : Measurable (w v) :=
    ((hom_rmj_max_measurable.comp hom_qhn_act_measurable).log.const_mul 2).exp
  -- the identity at one place, with the factors c_v
  have hloc (v : I) : ((((((c v)⁻¹ : ℝ≥0) : ℝ≥0∞) • homRmjQuadric (μ v)).prod
      ((c v : ℝ≥0∞) • homQhnTorus (μ v))).map (φ v)).withDensity
        (fun g => ENNReal.ofReal (w v g)) = homQhnGroup (μ v) := by
    have h1 : (((c v)⁻¹ : ℝ≥0) : ℝ≥0∞) * (c v : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_mul, inv_mul_cancel₀ (hc v), ENNReal.coe_one]
    have h2 : (((((c v)⁻¹ : ℝ≥0) : ℝ≥0∞) • homRmjQuadric (μ v)).prod
        ((c v : ℝ≥0∞) • homQhnTorus (μ v))) = (homRmjQuadric (μ v)).prod (homQhnTorus (μ v)) := by
      refine (Measure.prod_eq fun s t _ _ => ?_).symm
      rw [Measure.prod_prod, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_mul_mul_comm, h1, one_mul]
    rw [h2]
    exact (hom_qhn_local (μ v) hom_qhn_lift_measurable hom_qhn_lift_act).symm
  have hmass (v : I) (hv : v ∉ T₀) : homQhnGroup (μ v) (homRmjUnit Pl v) =
      ((((c v)⁻¹ : ℝ≥0) : ℝ≥0∞) • homRmjQuadric (μ v)) (homRmjIntegral Pl v) *
        ((c v : ℝ≥0∞) • homQhnTorus (μ v)) (homQhnUnits K v) := by
    have h1 : (((c v)⁻¹ : ℝ≥0) : ℝ≥0∞) * (c v : ℝ≥0∞) = 1 := by
      rw [← ENNReal.coe_mul, inv_mul_cancel₀ (hc v), ENNReal.coe_one]
    rw [hom_qhn_group_set Pl hPl v, hom_rmj_integral_set Pl hPl v,
      hom_qhn_group_mass (μ v) (hu v hv), Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_mul_mul_comm, h1,
      one_mul]
    rfl
  haveI (v : I) : SigmaFinite ((((((c v)⁻¹ : ℝ≥0) : ℝ≥0∞) • homRmjQuadric (μ v)).prod
      ((c v : ℝ≥0∞) • homQhnTorus (μ v))).map (φ v)) :=
    (homRhdOrbit (homQohTorus (K v)) hom_qhn_torus_embedding hom_qhn_act_measurable
      hom_qhn_lift_measurable hom_qhn_lift_act hom_qhn_fiber).sigmaFinite_map
  have hsplit (v : I) (hv : v ∉ T₀) (p : HomOhcQuadric (K v) × (K v)ˣ) :
      φ v p ∈ homRmjUnit Pl v ↔ p.1 ∈ homRmjIntegral Pl v ∧ p.2 ∈ homQhnUnits K v := by
    rw [hom_qhn_group_set Pl hPl v, hom_rmj_integral_set Pl hPl v]
    exact hom_qhn_integral_split (hu v hv) _ _
  have hE (T : Finset I) (hT0 : T₀ ⊆ T) (g : homOhcAdelicGroup Pl)
      (hg : ∀ v ∉ T, g.1 v ∈ homRmjUnit Pl v) :
      Real.exp (homQhnExponent Pl g) = ∏ v : T, w v (g.1 v) := by
    have h1 := hom_qhn_exponent_sum Pl g
    simp only [hom_qhn_places_abs Pl hPl] at h1
    have h2 : ∑ᶠ v, 2 * Real.log (homOhcMatMax homLmjAbs ((homOhcBase (K v)).pt <• g.1 v).1) =
        ∑ v ∈ T, 2 * Real.log (homOhcMatMax homLmjAbs ((homOhcBase (K v)).pt <• g.1 v).1) := by
      refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
      refine Classical.byContradiction fun h2 => ?_
      have hu' := hu v fun h => h2 (hT0 h)
      have h3 := (hom_qhn_group_set Pl hPl v) ▸ hg v h2
      have h4 := hom_ohc_integral_mul hu' hom_lmj_abs_nonneg (hom_ohc_integral_mul hu'
        hom_lmj_abs_nonneg (hom_ohc_integral_inv hom_lmj_abs_nonneg h3)
          (N := (homOhcBase (K v)).pt.1) fun i j => by
            fin_cases i <;> fin_cases j <;> simp [homOhcBase]) h3
      refine hv ?_
      show 2 * Real.log (homOhcMatMax homLmjAbs ((homOhcBase (K v)).pt <• g.1 v).1) = 0
      rw [hom_ohc_matMax_one hu' _ h4, Real.log_one, mul_zero]
    rw [h1, h2, Real.exp_sum]
    exact (Finset.prod_coe_sort T fun v => w v (g.1 v)).symm
  exact hom_qhn_product_disintegration (SU := homRmjIntegral Pl) (ST := homQhnUnits K)
    (SG := homRmjUnit Pl) hSU hST hSG hφ hw (fun v g => Real.exp_pos _) hloc hsplit hmass hΦ hΦv hE
    hU hT hG

end Adelic

open NumberField IsDedekindDomain
open scoped Topology

/-! ### The self-dual measures and the factors λ_v -/

section Dual

variable (F : Type*) [Field F] [NumberField F]

/-- The norm N(𝔡_w) of the different at a finite place: the norm of the w-part of the different of
𝒪_F over ℤ. -/
noncomputable def homQhnDifferent (w : HeightOneSpectrum (𝓞 F)) : ℕ :=
  Ideal.absNorm (w.maxPowDividing (differentIdeal ℤ (𝓞 F)))

theorem hom_qhn_different_pos (w : HeightOneSpectrum (𝓞 F)) : 0 < homQhnDifferent F w := by
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [homQhnDifferent, Ideal.absNorm_eq_zero_iff, HeightOneSpectrum.maxPowDividing] at h
  exact pow_ne_zero _ w.ne_bot h

theorem hom_qhn_different_ne : differentIdeal ℤ (𝓞 F) ≠ 0 := by
  intro h
  have h1 := coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)
  rw [h] at h1
  have h2 := FractionalIdeal.dual_ne_zero ℤ ℚ
    (one_ne_zero (α := FractionalIdeal (nonZeroDivisors (𝓞 F)) F))
  exact inv_ne_zero h2 (h1.symm.trans (by simp))

/-- N(𝔡_w) = 1 at almost all places. -/
theorem hom_qhn_different_finite : {w | homQhnDifferent F w ≠ 1}.Finite := by
  refine (Ideal.finite_mulSupport (hom_qhn_different_ne F)).subset fun w hw h => hw ?_
  have h1 : w.maxPowDividing (differentIdeal ℤ (𝓞 F)) = 1 := h
  rw [homQhnDifferent, h1, Ideal.one_eq_top, Ideal.absNorm_top]

/-- N(w) = #(𝒪_F/w). -/
noncomputable def homQhnNorm (w : HeightOneSpectrum (𝓞 F)) : ℝ≥0 := Ideal.absNorm w.asIdeal

theorem hom_qhn_norm_one_lt (w : HeightOneSpectrum (𝓞 F)) : 1 < homQhnNorm F w := by
  exact RingOfIntegers.HeightOneSpectrum.one_lt_absNorm_nnreal w

/-- The factor λ_v(P_U) of TeX 1171–1181 for P_U = ℤ with trivial Galois action: the local factor
L_v(1, ℚ) = (1 − N(v)⁻¹)⁻¹ at a finite place, and 1 at an infinite place. -/
noncomputable def homQhnFactor : InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F) → ℝ≥0
  | .inl _ => 1
  | .inr w => (1 - (homQhnNorm F w)⁻¹)⁻¹

theorem hom_qhn_factor_ne (v) : homQhnFactor F v ≠ 0 := by
  rcases v with w | w
  · exact one_ne_zero
  · exact inv_ne_zero (tsub_pos_of_lt (inv_lt_one_of_one_lt₀ (hom_qhn_norm_one_lt F w))).ne'

/-- The volume N(𝔡_w)^{-1/2} of 𝒪_w. -/
noncomputable def homQhnDualVol (w : HeightOneSpectrum (𝓞 F)) : ℝ≥0 :=
  NNReal.sqrt (homQhnDifferent F w : ℝ≥0)⁻¹

theorem hom_qhn_dual_vol_ne (w : HeightOneSpectrum (𝓞 F)) : homQhnDualVol F w ≠ 0 := by
  have h := hom_qhn_different_pos F w
  rw [homQhnDualVol, ne_eq, NNReal.sqrt_eq_zero, inv_eq_zero, Nat.cast_eq_zero]
  exact h.ne'

/-- The isometric isomorphism of the completion at a real place with ℝ. -/
noncomputable def homQhnReal (w : InfinitePlace F) (h : w.IsReal) :
    HomOhcCompletion F (.inl w) ≃+* ℝ :=
  InfinitePlace.Completion.ringEquivRealOfIsReal h

/-- The isometric isomorphism of the completion at a complex place with ℂ. -/
noncomputable def homQhnComplex (w : InfinitePlace F) (h : w.IsComplex) :
    HomOhcCompletion F (.inl w) ≃+* ℂ :=
  InfinitePlace.Completion.ringEquivComplexOfIsComplex h

theorem hom_qhn_real_isometry (w : InfinitePlace F) (h : w.IsReal) : Isometry (homQhnReal F w h) :=
  InfinitePlace.Completion.isometry_extensionEmbedding_of_isReal h

theorem hom_qhn_complex_isometry (w : InfinitePlace F) (h : w.IsComplex) :
    Isometry (homQhnComplex F w h) :=
  InfinitePlace.Completion.isometry_extensionEmbedding w

variable [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

open Classical in
/-- **The self-dual measures dx_v of TeX 1159–1168**, given by the values stated there: Lebesgue
measure at a real place, twice planar Lebesgue measure at a complex place, and at a finite place the
Haar measure with vol(𝒪_w) = N(𝔡_w)^{-1/2}. -/
noncomputable def homQhnDual : ∀ v, Measure (HomOhcCompletion F v)
  | .inl w => if h : w.IsReal then (volume : Measure ℝ).map (homQhnReal F w h).symm
    else ((2 : ℝ≥0∞) • (volume : Measure ℂ)).map
      (homQhnComplex F w (InfinitePlace.not_isReal_iff_isComplex.mp h)).symm
  | .inr w => ((homQhnDualVol F w : ℝ≥0∞) *
      (homQhnVol (Measure.addHaar : Measure (HomOhcCompletion F (.inr w))))⁻¹) • Measure.addHaar

theorem hom_qhn_dual_real (w : InfinitePlace F) (h : w.IsReal) :
    homQhnDual F (.inl w) = (volume : Measure ℝ).map (homQhnReal F w h).symm := dif_pos h

theorem hom_qhn_dual_complex (w : InfinitePlace F) (h : w.IsComplex) : homQhnDual F (.inl w) =
    ((2 : ℝ≥0∞) • (volume : Measure ℂ)).map (homQhnComplex F w h).symm :=
  dif_neg (InfinitePlace.not_isReal_iff_isComplex.mpr h)

/-- The image of a Haar measure under the inverse of an isometric isomorphism. -/
theorem hom_qhn_haar_symm {K L : Type*} [NormedAddCommGroup K] [NormedAddCommGroup L]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace L] [BorelSpace L] (e : K ≃+ L)
    (he : Isometry e) (m : Measure L) [m.IsAddHaarMeasure] : (m.map e.symm).IsAddHaarMeasure :=
  e.symm.isAddHaarMeasure_map m (he.right_inv e.apply_symm_apply).continuous he.continuous

/-- The image under an isometric isomorphism of the image under its inverse. -/
theorem hom_qhn_map_symm {K L : Type*} [NormedField K] [NormedField L] [MeasurableSpace K]
    [BorelSpace K] [MeasurableSpace L] [BorelSpace L] (e : K ≃+* L) (he : Isometry e)
    (m : Measure L) : (m.map e.symm).map e = m := by
  rw [Measure.map_map he.continuous.measurable
    (he.right_inv e.apply_symm_apply).continuous.measurable]
  have h : (e : K → L) ∘ e.symm = id := funext e.apply_symm_apply
  rw [h, Measure.map_id]

instance homQhnDualHaar : ∀ v, (homQhnDual F v).IsAddHaarMeasure
  | .inl w => by
    by_cases h : w.IsReal
    · rw [hom_qhn_dual_real F w h]
      exact hom_qhn_haar_symm (homQhnReal F w h).toAddEquiv (hom_qhn_real_isometry F w h) volume
    · have h' := InfinitePlace.not_isReal_iff_isComplex.mp h
      haveI : ((2 : ℝ≥0∞) • (volume : Measure ℂ)).IsAddHaarMeasure :=
        Measure.IsAddHaarMeasure.smul _ two_ne_zero ENNReal.ofNat_ne_top
      rw [hom_qhn_dual_complex F w h']
      exact hom_qhn_haar_symm (homQhnComplex F w h').toAddEquiv (hom_qhn_complex_isometry F w h') _
  | .inr w => by
    have h := hom_qhn_vol_ne (Measure.addHaar : Measure (HomOhcCompletion F (.inr w)))
    exact Measure.IsAddHaarMeasure.smul _ (mul_ne_zero
      (ENNReal.coe_ne_zero.mpr (hom_qhn_dual_vol_ne F w)) (ENNReal.inv_ne_zero.mpr h.2))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.inv_ne_top.mpr h.1))

/-- At a finite place vol(𝒪_w) = N(𝔡_w)^{-1/2}. -/
theorem hom_qhn_dual_vol (w : HeightOneSpectrum (𝓞 F)) :
    homQhnVol (homQhnDual F (.inr w)) = homQhnDualVol F w := by
  have h := hom_qhn_vol_ne (Measure.addHaar : Measure (HomOhcCompletion F (.inr w)))
  show ((homQhnDualVol F w : ℝ≥0∞) *
    (homQhnVol (Measure.addHaar : Measure (HomOhcCompletion F (.inr w))))⁻¹) *
      homQhnVol (Measure.addHaar : Measure (HomOhcCompletion F (.inr w))) = _
  rw [mul_assoc, ENNReal.inv_mul_cancel h.1 h.2, mul_one]

/-- **The values of the self-dual measures**, as in TeX 1160–1166. -/
theorem hom_qhn_dual_values :
    (∀ (w : InfinitePlace F) (h : w.IsReal), (homQhnDual F (.inl w)).map (homQhnReal F w h) =
      volume) ∧
    (∀ (w : InfinitePlace F) (h : w.IsComplex), (homQhnDual F (.inl w)).map (homQhnComplex F w h) =
      (2 : ℝ≥0∞) • volume) ∧
    ∀ w : HeightOneSpectrum (𝓞 F), homQhnDual F (.inr w) {x | homOhcAbs F (.inr w) x ≤ 1} =
      ENNReal.ofReal ((homQhnDifferent F w : ℝ) ^ (-(1 / 2) : ℝ)) := by
  refine ⟨fun w h => ?_, fun w h => ?_, fun w => ?_⟩
  · rw [hom_qhn_dual_real F w h]
    exact hom_qhn_map_symm _ (hom_qhn_real_isometry F w h) _
  · rw [hom_qhn_dual_complex F w h]
    exact hom_qhn_map_symm _ (hom_qhn_complex_isometry F w h) _
  · have h1 := hom_qhn_dual_vol F w
    unfold homQhnVol at h1
    simp only [hom_rmj_abs_number_field]
    rw [h1, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [homQhnDualVol, Real.coe_sqrt, Real.sqrt_eq_rpow, NNReal.coe_inv, NNReal.coe_natCast,
      Real.rpow_neg (Nat.cast_nonneg _), Real.inv_rpow (Nat.cast_nonneg _)]

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
/-- The finite places are nonarchimedean. -/
theorem hom_qhn_finite_ultra (w : HeightOneSpectrum (𝓞 F)) :
    HomQhnUltra (HomOhcCompletion F (.inr w)) := by
  intro x y
  simp only [← hom_rmj_abs_number_field]
  exact IsUltrametricDist.norm_add_le_max (S := w.adicCompletion F) x y

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
/-- The values of the norm are powers of N(w), so |x| < 1 means |x| ≤ N(w)⁻¹. -/
theorem hom_qhn_finite_gap (w : HeightOneSpectrum (𝓞 F)) {π : w.adicCompletionIntegers F}
    (hv : Valued.v (π : w.adicCompletion F) = Multiplicative.ofAdd (-1 : ℤ))
    (x : w.adicCompletion F) : ‖x‖ < 1 ↔ ‖x‖ ≤ ‖(π : w.adicCompletion F)‖ := by
  have hπ := place_uniformizer_norm w hv
  have hq : (1 : ℝ) < Ideal.absNorm w.asIdeal := by
    exact_mod_cast RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w
  have h0 : 0 < ‖(π : w.adicCompletion F)‖ := by rw [hπ]; exact inv_pos.mpr (zero_lt_one.trans hq)
  have h1 : ‖(π : w.adicCompletion F)‖ < 1 := by rw [hπ]; exact inv_lt_one_of_one_lt₀ hq
  refine ⟨fun h => ?_, fun h => h.trans_lt h1⟩
  by_cases hx : x = 0
  · rw [hx, norm_zero]; exact norm_nonneg _
  have h3 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.mp h3
  have h4 : ‖x‖ = ‖(π : w.adicCompletion F)‖ ^ (-n.toAdd) := by
    have h5 : Valued.v ((π : w.adicCompletion F) ^ (-n.toAdd)) = Valued.v x := by
      rw [map_zpow₀, hv, ← hn, ← WithZero.coe_zpow, ← ofAdd_zsmul]
      congr 1
      simp
    rw [← norm_zpow]
    show ((Valuation.RankOne.hom _ (Valued.v x) : ℝ≥0) : ℝ) =
      ((Valuation.RankOne.hom _ (Valued.v _) : ℝ≥0) : ℝ)
    rw [h5]
  rw [h4] at h ⊢
  have h6 : 0 < -n.toAdd := lt_of_not_ge fun h7 => h.not_le (one_le_zpow_of_nonpos₀ h0 h1.le h7)
  calc ‖(π : w.adicCompletion F)‖ ^ (-n.toAdd) ≤ ‖(π : w.adicCompletion F)‖ ^ (1 : ℤ) :=
        zpow_le_zpow_right_of_le_one₀ h0 h1.le h6
    _ = _ := zpow_one _

/-- **The residue field count**: the maximal ideal of 𝒪_w has the volume vol(𝒪_w)/N(w). -/
theorem hom_qhn_finite_residue (w : HeightOneSpectrum (𝓞 F))
    (μ : Measure (HomOhcCompletion F (.inr w))) [μ.IsAddHaarMeasure] :
    homQhnVolMax μ = (homQhnNorm F w : ℝ≥0∞)⁻¹ * homQhnVol μ := by
  obtain ⟨π, hπ0, -, hv⟩ := place_uniformizer_valuation w
  let ϖ : HomOhcCompletion F (.inr w) := (π : w.adicCompletion F)
  have h1 : homLmjAbs ϖ = (homQhnNorm F w : ℝ)⁻¹ := by
    rw [← hom_rmj_abs_number_field]
    exact place_uniformizer_norm w hv
  have h2 : {x : HomOhcCompletion F (.inr w) | homLmjAbs x < 1} = Metric.closedBall 0 ‖ϖ‖ := by
    ext x
    rw [mem_setOf_eq, mem_closedBall_zero_iff, ← hom_rmj_abs_number_field]
    exact hom_qhn_finite_gap F w hv x
  have h3 := hom_lmj_abs_ball μ ϖ
  rw [← h2, h1, ← hom_qhn_vol_ball] at h3
  refine h3.trans ?_
  congr 1
  rw [← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_inv (zero_lt_one.trans (hom_qhn_norm_one_lt F w)).ne']

end Dual

/-! ### Convergence -/

section Euler

variable (F : Type*) [Field F] [NumberField F]

/-- ∑_w N(w)⁻² converges. -/
theorem hom_qhn_summable :
    Summable fun w : HeightOneSpectrum (𝓞 F) => ((homQhnNorm F w : ℝ)⁻¹) ^ 2 := by
  haveI := countable_heightOneSpectrum F
  haveI := infinite_heightOneSpectrum F
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := HeightOneSpectrum (𝓞 F))
  rw [← e.summable_iff]
  refine (summable_prime_absNorm_rpow (K := F) e.injective one_pos).congr fun n => ?_
  have h : (0 : ℝ) ≤ Ideal.absNorm (e n).asIdeal := Nat.cast_nonneg _
  show _ = ((Ideal.absNorm (e n).asIdeal : ℝ≥0) : ℝ)⁻¹ ^ 2
  rw [NNReal.coe_natCast, Real.rpow_neg h, show (1 + 1 : ℝ) = (2 : ℕ) by norm_num,
    Real.rpow_natCast, inv_pow]

/-- **The product ∏_w (1 − N(w)⁻²) over the finite places converges, and it is not zero.** -/
theorem hom_qhn_euler : ∃ a : ℝ≥0, a ≠ 0 ∧
    HasProd (fun w : HeightOneSpectrum (𝓞 F) => 1 - (homQhnNorm F w)⁻¹ ^ 2) a := by
  have hq (w) : (homQhnNorm F w)⁻¹ ^ 2 < 1 :=
    pow_lt_one₀ (zero_le _) (inv_lt_one_of_one_lt₀ (hom_qhn_norm_one_lt F w)) two_ne_zero
  have h1 (w : HeightOneSpectrum (𝓞 F)) : ((1 - (homQhnNorm F w)⁻¹ ^ 2 : ℝ≥0) : ℝ) =
      1 + -((homQhnNorm F w : ℝ)⁻¹) ^ 2 := by
    rw [NNReal.coe_sub (hq w).le]
    push_cast
    ring
  have h2 := Real.summable_log_one_add_of_summable (hom_qhn_summable F).neg
  have hpos (w : HeightOneSpectrum (𝓞 F)) : 0 < 1 + -((homQhnNorm F w : ℝ)⁻¹) ^ 2 := by
    rw [← h1]
    exact_mod_cast tsub_pos_of_lt (hq w)
  obtain ⟨r, hr, h3⟩ : ∃ r : ℝ, 0 < r ∧
      HasProd (fun w : HeightOneSpectrum (𝓞 F) => 1 + -((homQhnNorm F w : ℝ)⁻¹) ^ 2) r :=
    ⟨_, Real.exp_pos _, Real.hasProd_of_hasSum_log hpos h2.hasSum⟩
  refine ⟨⟨r, hr.le⟩, fun h => hr.ne' (congrArg NNReal.toReal h), ?_⟩
  refine NNReal.tendsto_coe.mp ?_
  refine h3.congr fun s => ?_
  rw [NNReal.coe_prod]
  exact Finset.prod_congr rfl fun w _ => (h1 w).symm

/-- The products of the local masses over the places of F converge, and they are not zero. -/
theorem hom_qhn_mass_product (e k : ℕ) : ∃ a : ℝ≥0, a ≠ 0 ∧
    HasProd (Sum.elim (fun _ : InfinitePlace F => 1) fun w : HeightOneSpectrum (𝓞 F) =>
      (1 - (homQhnNorm F w)⁻¹ ^ 2) ^ e * homQhnDualVol F w ^ k) a := by
  obtain ⟨a, ha0, ha⟩ := hom_qhn_euler F
  have hf : {w | ¬ homQhnDualVol F w ^ k = 1}.Finite := by
    refine (hom_qhn_different_finite F).subset fun w hw h => hw ?_
    rw [homQhnDualVol, h, Nat.cast_one, inv_one, NNReal.sqrt_one, one_pow]
  have h1 := hasProd_prod_of_ne_finset_one (f := fun w => homQhnDualVol F w ^ k) (s := hf.toFinset)
    fun w hw => by
      by_contra h
      exact hw (hf.mem_toFinset.mpr h)
  have h2 : HasProd (fun w => (1 - (homQhnNorm F w)⁻¹ ^ 2) ^ e) (a ^ e) := by
    have h3 := ((continuous_pow e).tendsto a).comp ha
    exact h3.congr fun s => (Finset.prod_pow _ _ _).symm
  have h0 : a ^ e * ∏ w ∈ hf.toFinset, homQhnDualVol F w ^ k ≠ 0 :=
    mul_ne_zero (pow_ne_zero e ha0) (Finset.prod_ne_zero_iff.mpr fun w _ =>
      pow_ne_zero k (hom_qhn_dual_vol_ne F w))
  have h3 := h2.mul h1
  refine ⟨_, h0, ?_⟩
  refine (Function.Injective.hasProd_iff Sum.inr_injective (f := Sum.elim
    (fun _ : InfinitePlace F => 1) fun w : HeightOneSpectrum (𝓞 F) =>
      (1 - (homQhnNorm F w)⁻¹ ^ 2) ^ e * homQhnDualVol F w ^ k) ?_).mp h3
  rintro (w | w) hw
  · rfl
  · exact absurd ⟨w, rfl⟩ hw

/-- **The residue ρ_{P_U} of TeX 1171–1181** for P_U = ℤ with trivial Galois action: ρ is the limit
of (s − 1) ζ_F(s) as s decreases to 1, where ζ_F is the Euler product over the finite places.
Existence and positivity of the limit are Dedekind's theorem (class number formula), which is not in
this version of Mathlib. -/
def HomQhnResidue (ρ : ℝ≥0) : Prop :=
  ρ ≠ 0 ∧ Tendsto (fun s : ℝ => (s - 1) * ∏' w : HeightOneSpectrum (𝓞 F),
    (1 - (homQhnNorm F w : ℝ) ^ (-s))⁻¹) (𝓝[>] 1) (𝓝 (ρ : ℝ))

/-- The residue is determined by F. -/
theorem hom_qhn_residue_unique {ρ ρ' : ℝ≥0} (h : HomQhnResidue F ρ) (h' : HomQhnResidue F ρ') :
    ρ = ρ' := NNReal.coe_injective (tendsto_nhds_unique h.2 h'.2)

/-- The maximal ideals of the integers of ℚ are the primes. -/
theorem hom_qhn_rational_places : ∃ e : HeightOneSpectrum (𝓞 ℚ) ≃ Nat.Primes,
    ∀ w, (homQhnNorm ℚ w : ℝ) = (e w : ℕ) := by
  have hinj : Function.Injective (rationalPrimeBelow (K := ℚ)) := by
    intro v w h
    have h1 := primeFiber_encard_le_finrank (K := ℚ) (V := id) Function.injective_id
      (rationalPrimeBelow w)
    rw [Module.finrank_self, Nat.cast_one, encard_le_one_iff] at h1
    exact h1 v w h rfl
  let e := Equiv.ofBijective (fun w : HeightOneSpectrum (𝓞 ℚ) =>
    (⟨rationalPrimeBelow w, rationalPrimeBelow_prime w⟩ : Nat.Primes))
    ⟨fun v w h => hinj (congrArg Subtype.val h), fun p => by
      have h1 : (p : ℕ) ∈ range (rationalPrimeBelow (K := ℚ)) := by
        rw [range_rationalPrimeBelow]; exact p.2
      obtain ⟨w, hw⟩ := h1
      exact ⟨w, Subtype.ext hw⟩⟩
  refine ⟨e, fun w => ?_⟩
  have h2 : ((rationalPrimeBelow w : ℕ) : 𝓞 ℚ) ∈ w.asIdeal := by
    have h3 : (rationalPrimeBelow w : ℤ) ∈ w.asIdeal.under ℤ := by
      rw [← span_rationalPrimeBelow]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_comap, map_natCast] at h3
    exact h3
  have h4 : Ideal.absNorm w.asIdeal ∣ rationalPrimeBelow w := by
    have h5 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h2)
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 ℚ)),
      Algebra.norm_algebraMap_of_basis (RingOfIntegers.basis ℚ),
      ← Module.finrank_eq_card_basis (RingOfIntegers.basis ℚ),
      RingOfIntegers.rank, Module.finrank_self, pow_one, Int.natAbs_natCast] at h5
    exact h5
  have h6 := Nat.dvd_antisymm h4 (rationalPrimeBelow_dvd_absNorm w)
  show ((Ideal.absNorm w.asIdeal : ℝ≥0) : ℝ) = _
  rw [NNReal.coe_natCast, h6]
  rfl

/-- **The residue of ℚ is one.** -/
theorem hom_qhn_residue_rat : HomQhnResidue ℚ 1 := by
  obtain ⟨e, he⟩ := hom_qhn_rational_places
  refine ⟨one_ne_zero, ?_⟩
  have h1 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      intro h
      have h' : (s : ℂ) = 1 := h
      exact hs.ne' (by exact_mod_cast h')
  have h2 := riemannZeta_residue_one.comp h1
  have h3 : Tendsto (fun s : ℝ => (((s - 1) * ∏' w : HeightOneSpectrum (𝓞 ℚ),
      (1 - (homQhnNorm ℚ w : ℝ) ^ (-s))⁻¹ : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 ((1 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_one]
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have h4 := riemannZeta_eulerProduct_hasProd (s := (s : ℂ)) (by simpa using hs)
    have h5 (p : Nat.Primes) : (1 - ((p : ℕ) : ℂ) ^ (-(s : ℂ)))⁻¹ =
        (((1 - ((p : ℕ) : ℝ) ^ (-s))⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg]
    simp only [h5] at h4
    have h6 : riemannZeta s = ((∏' p : Nat.Primes, (1 - ((p : ℕ) : ℝ) ^ (-s))⁻¹ : ℝ) : ℂ) := by
      have h7 : HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℝ) ^ (-s))⁻¹)
          (riemannZeta s).re := by
        have h8 := (Complex.continuous_re.tendsto _).comp h4
        refine h8.congr fun t => ?_
        simp only [Function.comp_apply]
        rw [← Complex.ofReal_prod, Complex.ofReal_re]
      have h9 : HasProd (fun p : Nat.Primes => (((1 - ((p : ℕ) : ℝ) ^ (-s))⁻¹ : ℝ) : ℂ))
          (((riemannZeta s).re : ℝ) : ℂ) := by
        have h10 := (Complex.continuous_ofReal.tendsto _).comp h7
        refine h10.congr fun t => ?_
        simp only [Function.comp_apply, Complex.ofReal_prod]
      rw [h7.tprod_eq]
      exact h4.unique h9
    have h7 : ∏' w : HeightOneSpectrum (𝓞 ℚ), (1 - (homQhnNorm ℚ w : ℝ) ^ (-s))⁻¹ =
        ∏' p : Nat.Primes, (1 - ((p : ℕ) : ℝ) ^ (-s))⁻¹ := by
      simp only [he]
      exact e.tprod_eq fun p : Nat.Primes => (1 - ((p : ℕ) : ℝ) ^ (-s))⁻¹
    simp only [Function.comp_apply]
    rw [h7, h6]
    push_cast
    ring
  exact_mod_cast Complex.continuous_re.continuousAt.tendsto.comp h3

end Euler

/-! ### The specified measures over a number field -/

section Final

open Matrix MulOpposite
open scoped RightActions

variable (F : Type*) [Field F] [NumberField F]

/-- The infinite places, as a finite set of places. -/
noncomputable def homQhnInfinite : Finset (InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

theorem hom_qhn_infinite_mem (v) : v ∈ homQhnInfinite F ↔ ∃ w, v = Sum.inl w := by
  simp [homQhnInfinite, eq_comm]

theorem hom_qhn_infinite_ultra : ∀ v ∉ homQhnInfinite F, HomQhnUltra (HomOhcCompletion F v) := by
  rintro (w | w) hv
  · exact absurd ((hom_qhn_infinite_mem F _).mpr ⟨w, rfl⟩) hv
  · exact hom_qhn_finite_ultra F w

/-- A section a ↦ d(a) of Log, by ideles supported at one infinite place. -/
theorem hom_qhn_scaling [∀ v, MeasurableSpace (HomOhcCompletion F v)]
    [∀ v, BorelSpace (HomOhcCompletion F v)] :
    ∃ d : ℝ → homQhnIdeles (HomOhcCompletion F), Measurable d ∧
      (∀ a, homQhnLog (HomOhcCompletion F) (d a) = Multiplicative.ofAdd a) ∧
        ∀ a b, d (a + b) = d a * d b := by
  classical
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  let v₀ : InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F) := .inl w
  obtain ⟨j, hj, hjn⟩ : ∃ j : ℝ →+* HomOhcCompletion F v₀, Continuous j ∧ ∀ r, ‖j r‖ = |r| := by
    by_cases h : w.IsReal
    · let e := homQhnReal F w h
      have h1 : Isometry (e.symm : ℝ → HomOhcCompletion F v₀) :=
        (hom_qhn_real_isometry F w h).right_inv e.apply_symm_apply
      refine ⟨(e.symm : ℝ →+* HomOhcCompletion F v₀), h1.continuous, fun r => ?_⟩
      have h2 := h1.dist_eq r 0
      rwa [dist_zero_right, Real.norm_eq_abs, map_zero, dist_zero_right] at h2
    · let e := homQhnComplex F w (InfinitePlace.not_isReal_iff_isComplex.mp h)
      have h1 : Isometry (e.symm : ℂ → HomOhcCompletion F v₀) :=
        (hom_qhn_complex_isometry F w _).right_inv e.apply_symm_apply
      refine ⟨(e.symm : ℂ →+* HomOhcCompletion F v₀).comp Complex.ofRealHom,
        h1.continuous.comp Complex.continuous_ofReal, fun r => ?_⟩
      have h2 := h1.dist_eq (r : ℂ) 0
      rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, map_zero, dist_zero_right] at h2
  have hn : (w.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr InfinitePlace.mult_ne_zero
  have hj0 (a : ℝ) : j (Real.exp (a / w.mult)) ≠ 0 := fun h => by
    have h1 := hjn (Real.exp (a / w.mult))
    rw [h, norm_zero, abs_of_pos (Real.exp_pos _)] at h1
    exact (Real.exp_pos _).ne h1
  let δ : ℝ → (HomOhcCompletion F v₀)ˣ := fun a => Units.mk0 _ (hj0 a)
  have hδ : Measurable δ :=
    (hom_qhn_units_embedding (K := HomOhcCompletion F v₀)).measurable_comp_iff.mp
      (hj.measurable.comp (Real.measurable_exp.comp (measurable_id.div_const _)))
  have hδa (a : ℝ) : homLmjAbs (δ a : HomOhcCompletion F v₀) = Real.exp a := by
    rw [← hom_rmj_abs_number_field]
    show ‖j (Real.exp (a / w.mult))‖ ^ w.mult = _
    rw [hjn, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, mul_div_cancel₀ _ hn]
  have hδm (a b : ℝ) : δ (a + b) = δ a * δ b := Units.ext (by
    show j _ = j _ * j _
    rw [← map_mul, ← Real.exp_add, add_div])
  refine ⟨fun a => ⟨Pi.mulSingle v₀ (δ a), ?_⟩, ?_, fun a => ?_, fun a b => ?_⟩
  · refine (finite_singleton v₀).subset fun v hv => ?_
    by_contra h
    refine hv ?_
    show homLmjAbs (((Pi.mulSingle v₀ (δ a) : ∀ v, (HomOhcCompletion F v)ˣ) v :
      (HomOhcCompletion F v)ˣ) : HomOhcCompletion F v) = 1
    rw [Pi.mulSingle_eq_of_ne h, Units.val_one, map_one]
  · refine (measurable_pi_lambda _ fun v => ?_).subtype_mk
    by_cases h : v = v₀
    · subst h
      simpa only [Pi.mulSingle_eq_same] using hδ
    · simp only [Pi.mulSingle_eq_of_ne h]
      exact measurable_const
  · show Multiplicative.ofAdd (∑ᶠ v, Real.log (homLmjAbs (((Pi.mulSingle v₀ (δ a) :
      ∀ v, (HomOhcCompletion F v)ˣ) v : (HomOhcCompletion F v)ˣ) : HomOhcCompletion F v))) = _
    rw [finsum_eq_single _ v₀ fun v hv => by
      rw [Pi.mulSingle_eq_of_ne hv, Units.val_one, map_one, Real.log_one],
      Pi.mulSingle_eq_same, hδa, Real.log_exp]
  · refine Subtype.ext ?_
    show (Pi.mulSingle v₀ (δ (a + b)) : ∀ v, (HomOhcCompletion F v)ˣ) =
      Pi.mulSingle v₀ (δ a) * Pi.mulSingle v₀ (δ b)
    rw [hδm, Pi.mulSingle_mul]

variable [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

/-- The places of F. -/
local notation "Pl" => homOhcNumberField F

/-- **The specified measure ν of TeX 1205–1211** on U(𝔸) for U = T\SL₂: ν = ρ ∏_v λ_v⁻¹ dω_{H,v},
with the metric measures dω_{H,v} of 𝒪(2, 2) formed with the self-dual measures, and
λ_v = L_v(1, P_U) for P_U = ℤ. No constant is free. -/
def HomQhnNu (ρ : ℝ≥0) (ν : Measure (HomOhcAdelicQuadric Pl)) : Prop :=
  ∃ M : Measure (HomOhcAdelicQuadric Pl), HomQhnProduct (homRmjIntegral Pl)
    (fun v => (((homQhnFactor F v)⁻¹ : ℝ≥0) : ℝ≥0∞) • homRmjQuadric (homQhnDual F v))
      (homQhnInfinite F) M ∧ ν = (ρ : ℝ≥0∞) • M

/-- The Haar measure on T(𝔸) = 𝔸_Fˣ with the same factors: θ = ρ⁻¹ ∏_v λ_v d^×t_v. -/
def HomQhnTorusHaar (ρ : ℝ≥0) (θ : Measure (homQhnIdeles (HomOhcCompletion F))) : Prop :=
  ∃ M : Measure (homQhnIdeles (HomOhcCompletion F)),
    HomQhnProduct (homQhnUnits (HomOhcCompletion F))
      (fun v => (homQhnFactor F v : ℝ≥0∞) • homQhnTorus (homQhnDual F v)) (homQhnInfinite F) M ∧
      θ = ((ρ⁻¹ : ℝ≥0) : ℝ≥0∞) • M

/-- The measure dg = ∏_v |da ∧ db ∧ dd / b|_v on SL₂(𝔸), without convergence factors. -/
def HomQhnTamagawa (dg : Measure (homOhcAdelicGroup Pl)) : Prop :=
  HomQhnProduct (homRmjUnit Pl) (fun v => homQhnGroup (homQhnDual F v)) (homQhnInfinite F) dg

/-- The local masses at a finite place w, for q = N(w) and V = N(𝔡_w)^{-1/2}. -/
theorem hom_qhn_finite_masses (w : HeightOneSpectrum (𝓞 F)) :
    ((((homQhnFactor F (.inr w))⁻¹ : ℝ≥0) : ℝ≥0∞) • homRmjQuadric (homQhnDual F (.inr w)))
        (homRmjIntegral Pl (.inr w)) =
      ((1 - (homQhnNorm F w)⁻¹ ^ 2) * homQhnDualVol F w ^ 2 : ℝ≥0) ∧
    ((homQhnFactor F (.inr w) : ℝ≥0∞) • homQhnTorus (homQhnDual F (.inr w)))
        (homQhnUnits (HomOhcCompletion F) (.inr w)) = homQhnDualVol F w ∧
    homQhnGroup (homQhnDual F (.inr w)) (homRmjUnit Pl (.inr w)) =
      ((1 - (homQhnNorm F w)⁻¹ ^ 2) * homQhnDualVol F w ^ 3 : ℝ≥0) := by
  have hPl : HomRmjModuli Pl := hom_rmj_abs_number_field F
  obtain ⟨h1, h2, h3⟩ := hom_qhn_local_masses (homQhnDual F (.inr w)) (hom_qhn_finite_ultra F w)
    (hom_qhn_norm_one_lt F w) (hom_qhn_finite_residue F w _)
  rw [hom_qhn_dual_vol] at h1 h2 h3
  rw [hom_rmj_integral_set Pl hPl, hom_qhn_group_set Pl hPl, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_pow]
  refine ⟨?_, h2, h3⟩
  show ((((1 - (homQhnNorm F w)⁻¹)⁻¹)⁻¹ : ℝ≥0) : ℝ≥0∞) * _ = _
  rw [inv_inv]
  exact h1

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
/-- A family of local measures whose masses at the finite places are (1 − N(w)⁻²)^e N(𝔡_w)^{-k/2}
has a convergent product of masses, with a limit that is not zero. -/
theorem hom_qhn_convergent {Y : InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F) → Type*}
    [∀ v, MeasurableSpace (Y v)] {S : ∀ v, Set (Y v)} {m : ∀ v, Measure (Y v)} (e k : ℕ)
    (h : ∀ w, m (.inr w) (S (.inr w)) =
      ((1 - (homQhnNorm F w)⁻¹ ^ 2) ^ e * homQhnDualVol F w ^ k : ℝ≥0)) :
    (∀ v ∉ homQhnInfinite F, m v (S v) ≠ 0 ∧ m v (S v) ≠ ∞) ∧
      Multipliable (homQhnTail S m (homQhnInfinite F)) ∧
        ∏' v, homQhnTail S m (homQhnInfinite F) v ≠ 0 := by
  classical
  have h1 : homQhnTail S m (homQhnInfinite F) = Sum.elim (fun _ => 1)
      fun w => (1 - (homQhnNorm F w)⁻¹ ^ 2) ^ e * homQhnDualVol F w ^ k := by
    funext v
    rcases v with w | w
    · exact if_pos ((hom_qhn_infinite_mem F _).mpr ⟨w, rfl⟩)
    · have h2 : Sum.inr w ∉ homQhnInfinite F := fun h3 => by
        obtain ⟨w', hw'⟩ := (hom_qhn_infinite_mem F _).mp h3
        exact Sum.inr_ne_inl hw'
      refine (if_neg h2).trans ?_
      rw [h w, ENNReal.toNNReal_coe]
      rfl
  obtain ⟨a, ha0, ha⟩ := hom_qhn_mass_product F e k
  refine ⟨?_, by rw [h1]; exact ha.multipliable, by rw [h1, ha.tprod_eq]; exact ha0⟩
  rintro (w | w) hv
  · exact absurd ((hom_qhn_infinite_mem F _).mpr ⟨w, rfl⟩) hv
  · rw [h w]
    refine ⟨ENNReal.coe_ne_zero.mpr (mul_ne_zero (pow_ne_zero e ?_)
      (pow_ne_zero k (hom_qhn_dual_vol_ne F w))), ENNReal.coe_ne_top⟩
    exact (tsub_pos_of_lt (pow_lt_one₀ (zero_le _)
      (inv_lt_one_of_one_lt₀ (hom_qhn_norm_one_lt F w)) two_ne_zero)).ne'

theorem hom_qhn_convergent_all :
    ((∀ v ∉ homQhnInfinite F, ((((homQhnFactor F v)⁻¹ : ℝ≥0) : ℝ≥0∞) • homRmjQuadric
        (homQhnDual F v)) (homRmjIntegral Pl v) ≠ 0 ∧ ((((homQhnFactor F v)⁻¹ : ℝ≥0) : ℝ≥0∞) •
          homRmjQuadric (homQhnDual F v)) (homRmjIntegral Pl v) ≠ ∞) ∧
      Multipliable (homQhnTail (homRmjIntegral Pl) (fun v => (((homQhnFactor F v)⁻¹ : ℝ≥0) : ℝ≥0∞) •
        homRmjQuadric (homQhnDual F v)) (homQhnInfinite F)) ∧
      ∏' v, homQhnTail (homRmjIntegral Pl) (fun v => (((homQhnFactor F v)⁻¹ : ℝ≥0) : ℝ≥0∞) •
        homRmjQuadric (homQhnDual F v)) (homQhnInfinite F) v ≠ 0) ∧
    ((∀ v ∉ homQhnInfinite F, ((homQhnFactor F v : ℝ≥0∞) • homQhnTorus (homQhnDual F v))
        (homQhnUnits (HomOhcCompletion F) v) ≠ 0 ∧ ((homQhnFactor F v : ℝ≥0∞) •
          homQhnTorus (homQhnDual F v)) (homQhnUnits (HomOhcCompletion F) v) ≠ ∞) ∧
      Multipliable (homQhnTail (homQhnUnits (HomOhcCompletion F)) (fun v =>
        (homQhnFactor F v : ℝ≥0∞) • homQhnTorus (homQhnDual F v)) (homQhnInfinite F)) ∧
      ∏' v, homQhnTail (homQhnUnits (HomOhcCompletion F)) (fun v =>
        (homQhnFactor F v : ℝ≥0∞) • homQhnTorus (homQhnDual F v)) (homQhnInfinite F) v ≠ 0) ∧
    ((∀ v ∉ homQhnInfinite F, homQhnGroup (homQhnDual F v) (homRmjUnit Pl v) ≠ 0 ∧
        homQhnGroup (homQhnDual F v) (homRmjUnit Pl v) ≠ ∞) ∧
      Multipliable (homQhnTail (homRmjUnit Pl) (fun v => homQhnGroup (homQhnDual F v))
        (homQhnInfinite F)) ∧
      ∏' v, homQhnTail (homRmjUnit Pl) (fun v => homQhnGroup (homQhnDual F v))
        (homQhnInfinite F) v ≠ 0) := by
  refine ⟨hom_qhn_convergent F 1 2 fun w => ?_, hom_qhn_convergent F 0 1 fun w => ?_,
    hom_qhn_convergent F 1 3 fun w => ?_⟩
  · rw [pow_one]; exact (hom_qhn_finite_masses F w).1
  · rw [pow_zero, one_mul, pow_one]; exact (hom_qhn_finite_masses F w).2.1
  · rw [pow_one]; exact (hom_qhn_finite_masses F w).2.2

theorem hom_qhn_sets_measurable :
    (∀ v, MeasurableSet (homRmjIntegral Pl v)) ∧
      (∀ v, MeasurableSet (homQhnUnits (HomOhcCompletion F) v)) ∧
        ∀ v, MeasurableSet (homRmjUnit Pl v) := by
  have hPl : HomRmjModuli Pl := hom_rmj_abs_number_field F
  refine ⟨fun v => ?_, hom_qhn_units_measurable, fun v => ?_⟩
  · rw [hom_rmj_integral_set Pl hPl v]; exact hom_rmj_integral_measurable
  · rw [hom_qhn_group_set Pl hPl v]; exact hom_qhn_group_integral_measurable

instance homQhnFactorFinite (v) : IsFiniteMeasure
    ((((homQhnFactor F v)⁻¹ : ℝ≥0) : ℝ≥0∞) • homRmjQuadric (homQhnDual F v)) :=
  (homRmjQuadric (homQhnDual F v)).smul_finite ENNReal.coe_ne_top

instance homQhnFactorSigma (v) : SigmaFinite
    ((homQhnFactor F v : ℝ≥0∞) • homQhnTorus (homQhnDual F v)) :=
  inferInstanceAs (SigmaFinite (homQhnFactor F v • homQhnTorus (homQhnDual F v)))

/-- **Existence and uniqueness of the specified measures.** For every ρ there is exactly one measure
ν = ρ ∏ λ_v⁻¹ dω_{H,v} on U(𝔸), one θ = ρ⁻¹ ∏ λ_v d^×t_v on T(𝔸), and one dg = ∏ dg_v on SL₂(𝔸). The
infinite products converge. -/
theorem hom_qhn_specified (ρ : ℝ≥0) : (∃! ν, HomQhnNu F ρ ν) ∧ (∃! θ, HomQhnTorusHaar F ρ θ) ∧
    ∃! dg, HomQhnTamagawa F dg := by
  obtain ⟨h1, h2, h3⟩ := hom_qhn_convergent_all F
  obtain ⟨s1, s2, s3⟩ := hom_qhn_sets_measurable F
  obtain ⟨MU, hU⟩ := hom_qhn_exists (S := homRmjIntegral Pl) s1 h1.1 h1.2.1
  obtain ⟨MT, hT⟩ := hom_qhn_exists (S := homQhnUnits (HomOhcCompletion F)) s2 h2.1 h2.2.1
  obtain ⟨MG, hG⟩ := hom_qhn_exists (S := homRmjUnit Pl) s3 h3.1 h3.2.1
  refine ⟨⟨_, ⟨MU, hU, rfl⟩, ?_⟩, ⟨_, ⟨MT, hT, rfl⟩, ?_⟩, ⟨MG, hG, fun M hM => ?_⟩⟩
  · rintro _ ⟨M, hM, rfl⟩
    exact congrArg (fun m : Measure (HomOhcAdelicQuadric Pl) => (ρ : ℝ≥0∞) • m)
      (hom_qhn_unique (S := homRmjIntegral Pl) s1 hM hU)
  · rintro _ ⟨M, hM, rfl⟩
    exact congrArg (fun m : Measure (homQhnIdeles (HomOhcCompletion F)) => ((ρ⁻¹ : ℝ≥0) : ℝ≥0∞) • m)
      (hom_qhn_unique (S := homQhnUnits (HomOhcCompletion F)) s2 hM hT)
  · exact hom_qhn_unique (S := homRmjUnit Pl) s3 hM hG

variable {F}

theorem hom_qhn_sigma {ρ : ℝ≥0} {ν : Measure (HomOhcAdelicQuadric Pl)}
    {θ : Measure (homQhnIdeles (HomOhcCompletion F))}
    {dg : Measure (homOhcAdelicGroup Pl)}
    (hν : HomQhnNu F ρ ν) (hθ : HomQhnTorusHaar F ρ θ)
    (hg : HomQhnTamagawa F dg) : SigmaFinite ν ∧ SigmaFinite θ ∧ SigmaFinite dg := by
  obtain ⟨s1, s2, s3⟩ := hom_qhn_sets_measurable F
  obtain ⟨MU, hU, rfl⟩ := hν
  obtain ⟨MT, hT, rfl⟩ := hθ
  haveI : SigmaFinite MU := hom_qhn_sigmaFinite (S := homRmjIntegral Pl) s1 hU
  haveI : SigmaFinite MT := hom_qhn_sigmaFinite (S := homQhnUnits (HomOhcCompletion F)) s2 hT
  exact ⟨inferInstanceAs (SigmaFinite (ρ • MU)), inferInstanceAs (SigmaFinite (ρ⁻¹ • MT)),
    hom_qhn_sigmaFinite (S := homRmjUnit Pl) s3 hg⟩

/-- **Invariance.** θ is invariant on T(𝔸), and dg is right invariant on SL₂(𝔸). -/
theorem hom_qhn_invariant {ρ : ℝ≥0} {θ : Measure (homQhnIdeles (HomOhcCompletion F))}
    {dg : Measure (homOhcAdelicGroup Pl)} (hθ : HomQhnTorusHaar F ρ θ) (hg : HomQhnTamagawa F dg) :
    θ.IsMulRightInvariant ∧ dg.IsMulRightInvariant := by
  classical
  have hPl : HomRmjModuli Pl := hom_rmj_abs_number_field F
  obtain ⟨-, s2, s3⟩ := hom_qhn_sets_measurable F
  haveI := hom_rhd_subgroup_mul (homOhcAdelicGroup Pl)
  haveI := hom_rhd_subgroup_mul (homQhnIdeles (HomOhcCompletion F))
  refine ⟨⟨fun t => ?_⟩, ⟨fun x => ?_⟩⟩
  · obtain ⟨MT, hT, rfl⟩ := hθ
    rw [Measure.map_smul]
    congr 1
    have hf : {v | ¬ t.1 v ∈ homQhnUnits (HomOhcCompletion F) v}.Finite := t.2
    refine hom_qhn_product_map (S := homQhnUnits (HomOhcCompletion F)) s2 hT
      (measurable_mul_const t) (t := fun v y => y * t.1 v) (fun v => ?_) (fun _ _ => rfl)
      hf.toFinset fun v hv y => ?_
    · refine ⟨measurable_mul_const _, ?_⟩
      rw [Measure.map_smul, map_mul_right_eq_self]
    · have h1 : homLmjAbs (t.1 v : HomOhcCompletion F v) = 1 := by
        by_contra h
        exact hv (hf.mem_toFinset.mpr h)
      show homLmjAbs ((y : HomOhcCompletion F v) * (t.1 v : HomOhcCompletion F v)) = 1 ↔ _
      rw [map_mul, h1, mul_one]
      exact Iff.rfl
  · have hf : {v | ¬ x.1 v ∈ homRmjUnit Pl v}.Finite := x.2
    refine hom_qhn_product_map (S := homRmjUnit Pl) s3 hg
      (measurable_mul_const x) (t := fun v y => y * x.1 v)
      (fun v => measurePreserving_mul_right _ _) (fun _ _ => rfl)
      (hf.toFinset ∪ homQhnInfinite F) fun v hv y => ?_
    have h1 : x.1 v ∈ homRmjUnit Pl v := by
      by_contra h
      exact hv (Finset.mem_union_left _ (hf.mem_toFinset.mpr h))
    have hu := hom_qhn_infinite_ultra F v fun h => hv (Finset.mem_union_right _ h)
    rw [hom_qhn_group_set Pl hPl v] at h1 ⊢
    have h0 := hom_lmj_abs_nonneg (K := HomOhcCompletion F v)
    constructor
    · intro h
      have h2 := hom_ohc_integral_mul hu h0 h (hom_ohc_integral_inv h0 h1)
      rw [← SpecialLinearGroup.coe_mul, mul_inv_cancel_right] at h2
      exact h2
    · exact fun h => hom_ohc_integral_mul hu h0 h h1

/-- **Equation (13.5) for T\SL₂ over a number field**, with the specified measures. Let
ν = ρ ∏ λ_v⁻¹ dω_{H,v}, θ = ρ⁻¹ ∏ λ_v d^×t_v and dg = ∏ dg_v, formed with the self-dual measures.
Let μ be the measure on T(𝔸)¹ = ker(Log) given by θ and Lebesgue measure da. Then μ is a right
invariant measure, d_r h = da × μ is θ, and dg = exp(h_z(g)) dν(y) d_r h. The constant is one.
The value of ρ does not matter here, since it cancels. -/
theorem hom_qhn_right_haar {ρ : ℝ≥0} {ν : Measure (HomOhcAdelicQuadric Pl)}
    {θ : Measure (homQhnIdeles (HomOhcCompletion F))}
    {dg : Measure (homOhcAdelicGroup Pl)}
    (hρ : ρ ≠ 0) (hν : HomQhnNu F ρ ν) (hθ : HomQhnTorusHaar F ρ θ)
    (hg : HomQhnTamagawa F dg) {d : ℝ → homQhnIdeles (HomOhcCompletion F)} (hd : Measurable d)
    (hLd : ∀ a, homQhnLog (HomOhcCompletion F) (d a) = Multiplicative.ofAdd a)
    (hda : ∀ a b, d (a + b) = d a * d b) :
    let μ := homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ
    SigmaFinite μ ∧ μ.IsMulRightInvariant ∧
      homRhdStab (homQhnLog (HomOhcCompletion F)) volume μ d = θ ∧
      dg = homRhdMeasure (homQhnTorusMap Pl (hom_rmj_abs_number_field F))
        (homQhnSection Pl (hom_rmj_abs_number_field F)) (homQhnLog (HomOhcCompletion F)) d ν volume
          μ (homQhnExponent Pl) := by
  intro μ
  obtain ⟨-, h2, -⟩ := hom_qhn_sigma hν hθ hg
  obtain ⟨h3, -⟩ := hom_qhn_invariant hθ hg
  haveI := hom_rhd_subgroup_mul (homQhnIdeles (HomOhcCompletion F))
  haveI := hom_rhd_subgroup_inv (homQhnIdeles (HomOhcCompletion F))
  obtain ⟨k1, k2, k3⟩ := hom_qhn_kernel (homQhnLog (HomOhcCompletion F)) hom_qhn_log_measurable hd
    hLd hda θ
  refine ⟨k1, k2, k3, ?_⟩
  obtain ⟨s1, s2, -⟩ := hom_qhn_sets_measurable F
  have k4 : homRhdStab (homQhnLog (HomOhcCompletion F)) volume μ d = θ := k3
  rw [homRhdMeasure, k4]
  obtain ⟨MU, hU, rfl⟩ := hν
  obtain ⟨MT, hT, rfl⟩ := hθ
  haveI : SigmaFinite MU := hom_qhn_sigmaFinite (S := homRmjIntegral Pl) s1 hU
  haveI : SigmaFinite MT := hom_qhn_sigmaFinite (S := homQhnUnits (HomOhcCompletion F)) s2 hT
  rw [hom_qhn_prod_smul, mul_inv_cancel₀ hρ, ENNReal.coe_one, one_smul]
  exact hom_qhn_adelic Pl (hom_rmj_abs_number_field F) (hom_qhn_infinite_ultra F)
    (homQhnDual F) (hom_qhn_factor_ne F) hU hT hg

/-- **The specified ν and the measure of #47.** Let M be a restricted product of the measures
κ_v dω_{H,v} normalized by mass one on U(𝒪_v) at almost all places. Then ν = C M, with
C = ρ ∏_v λ_v⁻¹ κ_v⁻¹. The product converges and C is not zero. -/
theorem hom_qhn_compare {ρ : ℝ≥0} {ν : Measure (HomOhcAdelicQuadric Pl)}
    (hρ : ρ ≠ 0) (hν : HomQhnNu F ρ ν)
    {κ : InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F) → ℝ≥0∞} {M : Measure (HomOhcAdelicQuadric Pl)}
    (hM : HomRmjAdelic Pl (homQhnDual F) κ M) :
    Multipliable (fun v => (homQhnFactor F v)⁻¹ * (κ v).toNNReal⁻¹) ∧
      ρ * ∏' v, (homQhnFactor F v)⁻¹ * (κ v).toNNReal⁻¹ ≠ 0 ∧
      ν = ((ρ * ∏' v, (homQhnFactor F v)⁻¹ * (κ v).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) • M := by
  classical
  obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := hom_qhn_convergent_all F
  obtain ⟨s1, -, -⟩ := hom_qhn_sets_measurable F
  obtain ⟨MU, hU, rfl⟩ := hν
  let a : InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F) → ℝ≥0 :=
    fun v => (homQhnFactor F v)⁻¹ * (κ v).toNNReal⁻¹
  have hκ (v) : (κ v).toNNReal ≠ 0 := (ENNReal.toNNReal_pos (hM.pos v) (hM.finite v)).ne'
  have hκ' (v) : ((κ v).toNNReal : ℝ≥0∞) = κ v := ENNReal.coe_toNNReal (hM.finite v)
  have ha0 (v) : a v ≠ 0 := mul_ne_zero (inv_ne_zero (hom_qhn_factor_ne F v)) (inv_ne_zero (hκ v))
  have hf : {v | ¬ (κ v • homRmjQuadric (homQhnDual F v)) (homRmjIntegral Pl v) = 1}.Finite :=
    hM.unit
  let T := hf.toFinset ∪ homQhnInfinite F
  let g := homQhnTail (homRmjIntegral Pl) (fun v => (((homQhnFactor F v)⁻¹ : ℝ≥0) : ℝ≥0∞) •
    homRmjQuadric (homQhnDual F v)) (homQhnInfinite F)
  have hg0 (v) : g v ≠ 0 := by
    simp only [g, homQhnTail]
    split_ifs with h
    · exact one_ne_zero
    · exact (ENNReal.toNNReal_pos (h1 v h).1 (h1 v h).2).ne'
  -- outside T the constants are the masses of the specified measures
  have hag (v) (hv : v ∉ T) : a v = g v := by
    have h4 : κ v * homRmjQuadric (homQhnDual F v) (homRmjIntegral Pl v) = 1 := by
      by_contra h
      exact hv (Finset.mem_union_left _ (hf.mem_toFinset.mpr h))
    have h5 : homRmjQuadric (homQhnDual F v) (homRmjIntegral Pl v) =
        (((κ v).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv (hκ v), hκ']
      exact ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans h4)
    refine Eq.symm ((if_neg fun h => hv (Finset.mem_union_right _ h)).trans ?_)
    rw [Measure.smul_apply, smul_eq_mul, h5, ← ENNReal.coe_mul, ENNReal.toNNReal_coe]
  have hr := hasProd_prod_of_ne_finset_one (f := fun v => a v * (g v)⁻¹) (s := T) fun v hv => by
    beta_reduce; rw [hag v hv, mul_inv_cancel₀ (hg0 v)]
  have ha : HasProd a ((∏' v, g v) * ∏ v ∈ T, a v * (g v)⁻¹) := by
    refine (h2.hasProd.mul hr).congr_fun fun v => ?_
    rw [mul_left_comm, mul_inv_cancel₀ (hg0 v), mul_one]
  have hP0 : ∏' v, a v ≠ 0 := by
    rw [ha.tprod_eq]
    exact mul_ne_zero h3 (Finset.prod_ne_zero_iff.mpr fun v _ =>
      mul_ne_zero (ha0 v) (inv_ne_zero (hg0 v)))
  refine ⟨ha.multipliable, mul_ne_zero hρ hP0, ?_⟩
  haveI (v) : IsFiniteMeasure (κ v • homRmjQuadric (homQhnDual F v)) :=
    (homRmjQuadric (homQhnDual F v)).smul_finite (hM.finite v)
  have h4 : HomQhnProduct (homRmjIntegral Pl) (fun v => κ v • homRmjQuadric (homQhnDual F v)) T M :=
    hom_qhn_of_rmj hM.product fun v hv => by
      by_contra h
      exact hv (Finset.mem_union_left _ (hf.mem_toFinset.mpr h))
  have h5 := hom_qhn_scale h4 ha0 ha.multipliable
  have h6 : (fun v => (a v : ℝ≥0∞) • κ v • homRmjQuadric (homQhnDual F v)) =
      fun v => (((homQhnFactor F v)⁻¹ : ℝ≥0) : ℝ≥0∞) • homRmjQuadric (homQhnDual F v) := by
    funext v
    rw [smul_smul]
    congr 1
    rw [← hκ' v, ← ENNReal.coe_mul]
    congr 1
    show (homQhnFactor F v)⁻¹ * (κ v).toNNReal⁻¹ * (κ v).toNNReal = _
    rw [mul_assoc, inv_mul_cancel₀ (hκ v), mul_one]
  rw [h6] at h5
  have h7 := hom_qhn_unique (S := homRmjIntegral Pl) s1 hU h5
  rw [ENNReal.coe_mul, ← smul_smul]
  exact congrArg (fun m : Measure (HomOhcAdelicQuadric Pl) => (ρ : ℝ≥0∞) • m) h7

/-- The specified measure is not zero and satisfies the transformation law of #47. -/
theorem hom_qhn_nu_metric {ρ : ℝ≥0} {ν : Measure (HomOhcAdelicQuadric Pl)}
    (hρ : ρ ≠ 0) (hν : HomQhnNu F ρ ν) :
    ν ≠ 0 ∧ HomRhdMetric (homQhnAct Pl) (homQhnExponent Pl) ν := by
  have hPl : HomRmjModuli Pl := hom_rmj_abs_number_field F
  obtain ⟨κ, M, hM⟩ := hom_rmj_adelic_exists Pl hPl (homQhnDual F)
  obtain ⟨-, h1, h2⟩ := hom_qhn_compare hρ hν hM
  rw [h2]
  refine ⟨fun h => hom_rmj_adelic_ne_zero Pl hM ?_,
    hom_rmj_smul (hom_rmj_adelic_metric Pl hPl hM) _⟩
  refine Measure.measure_univ_eq_zero.mp ?_
  have h3 := congrArg (fun m => m univ) h
  simp only [Measure.smul_apply, smul_eq_mul, Measure.coe_zero, Pi.zero_apply] at h3
  exact (mul_eq_zero.mp h3).resolve_left (ENNReal.coe_ne_zero.mpr h1)

end Final

/-! ### The explicit set, the mass and the final statements -/

section Box

variable {K : Type*} [NontriviallyNormedField K]

/-- The set of g = (a, b; c, d) in SL₂(K) with ‖b − 1‖ ≤ 1/2, ‖a‖ ≤ 1 and ‖d‖ ≤ 1. -/
def homQhnBox (K : Type*) [NontriviallyNormedField K] : Set (Matrix.SpecialLinearGroup (Fin 2) K) :=
  {g | ‖g.1 0 1 - 1‖ ≤ 1 / 2 ∧ ‖g.1 0 0‖ ≤ 1 ∧ ‖g.1 1 1‖ ≤ 1}

variable [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

omit [ProperSpace K] in
theorem hom_qhn_box_measurable : MeasurableSet (homQhnBox K) := by
  have h (i j : Fin 2) := hom_lmj_entry (K := K) i j
  exact (measurableSet_le ((h 0 1).sub_const 1).norm measurable_const).inter
    ((measurableSet_le (h 0 0).norm measurable_const).inter
      (measurableSet_le (h 1 1).norm measurable_const))

/-- The box has finite positive Haar measure, over every local field. -/
theorem hom_qhn_box_mass (μ : Measure K) [μ.IsAddHaarMeasure] :
    homQhnGroup μ (homQhnBox K) ≠ 0 ∧ homQhnGroup μ (homQhnBox K) ≠ ∞ := by
  let D : Set K := Metric.closedBall 0 1
  let D₁ : Set K := Metric.closedBall 1 (1 / 2)
  have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hD₁ : MeasurableSet D₁ := Metric.isClosed_closedBall.measurableSet
  have hV0 : μ D ≠ 0 := (Metric.measure_closedBall_pos μ _ one_pos).ne'
  have hV1 : μ D ≠ ∞ := measure_closedBall_lt_top.ne
  have hW0 : μ D₁ ≠ 0 := (Metric.measure_closedBall_pos μ _ (by norm_num)).ne'
  have hW1 : μ D₁ ≠ ∞ := measure_closedBall_lt_top.ne
  have h1 : homQhnGroup μ (homQhnBox K) =
      (∫⁻ b in D₁, ENNReal.ofReal (homLmjAbs b)⁻¹ ∂μ) * (μ D * μ D) := by
    rw [← lintegral_indicator_one hom_qhn_box_measurable,
      hom_qhn_group_lintegral μ (measurable_one.indicator hom_qhn_box_measurable),
      ← lintegral_indicator hD₁, ← lintegral_mul_const _ (hom_qhn_inv_measurable.indicator hD₁)]
    refine lintegral_congr fun b => ?_
    by_cases hb : b = 0
    · have h2 : (0 : K) ∉ D₁ := by simp [D₁]; norm_num
      rw [hb, indicator_of_not_mem h2]
      simp
    have h2 (a d : K) : (homQhnBox K).indicator
        (1 : Matrix.SpecialLinearGroup (Fin 2) K → ℝ≥0∞) (homQhnEntries (b, a, d)) =
        D₁.indicator 1 b * (D.indicator 1 a * D.indicator 1 d) := by
      have h3 : homQhnEntries (b, a, d) ∈ homQhnBox K ↔ b ∈ D₁ ∧ a ∈ D ∧ d ∈ D := by
        unfold homQhnBox
        rw [mem_setOf_eq, hom_qhn_entries_val (p := (b, a, d)) hb]
        simp [D, D₁, dist_eq_norm]
      by_cases h4 : b ∈ D₁ <;> by_cases h5 : a ∈ D <;> by_cases h6 : d ∈ D <;>
        simp [indicator, h3, h4, h5, h6]
    have hi : Measurable (D.indicator (1 : K → ℝ≥0∞)) := measurable_one.indicator hD
    simp only [h2]
    have h3 (a : K) : ∫⁻ d, D₁.indicator (1 : K → ℝ≥0∞) b * (D.indicator 1 a * D.indicator 1 d) ∂μ =
        D₁.indicator 1 b * μ D * D.indicator 1 a := by
      rw [lintegral_const_mul _ (hi.const_mul _), lintegral_const_mul _ hi,
        lintegral_indicator_one hD]
      ring
    simp only [h3]
    rw [lintegral_const_mul _ hi, lintegral_indicator_one hD]
    by_cases h4 : b ∈ D₁ <;> simp [h4, mul_assoc]
  have hlow (b : K) (hb : b ∈ D₁) : 1 / 2 ≤ ‖b‖ ∧ ‖b‖ ≤ 3 / 2 := by
    have h2 : ‖b - 1‖ ≤ 1 / 2 := by simpa [D₁, dist_eq_norm] using hb
    have h3 := norm_sub_norm_le 1 b
    have h4 := norm_sub_norm_le b 1
    rw [norm_one] at h3 h4
    rw [norm_sub_rev] at h3
    constructor <;> linarith
  obtain ⟨c, hc0, hc⟩ := NormedField.exists_norm_lt K (r := 1 / 2) (by norm_num)
  obtain ⟨e, he⟩ := NormedField.exists_lt_norm K (3 / 2)
  have hc' := hom_lmj_abs_pos (norm_pos_iff.mp hc0)
  have h2 : ∫⁻ b in D₁, ENNReal.ofReal (homLmjAbs b)⁻¹ ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW1)
      ((setLIntegral_mono (g := fun _ => ENNReal.ofReal (homLmjAbs c)⁻¹) measurable_const
        fun b hb => ENNReal.ofReal_le_ofReal (inv_anti₀ hc' (hom_lmj_abs_mono
          (hc.le.trans (hlow b hb).1)))).trans (setLIntegral_const _ _).le)
  have h3 : ∫⁻ b in D₁, ENNReal.ofReal (homLmjAbs b)⁻¹ ∂μ ≠ 0 := by
    have he0 := hom_lmj_abs_pos (a := e) (norm_pos_iff.mp (lt_trans (by norm_num) he))
    have h4 : ENNReal.ofReal (homLmjAbs e)⁻¹ * μ D₁ ≤
        ∫⁻ b in D₁, ENNReal.ofReal (homLmjAbs b)⁻¹ ∂μ := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono hom_qhn_inv_measurable fun b hb => ENNReal.ofReal_le_ofReal
        (inv_anti₀ (hom_lmj_abs_pos (norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hlow b hb).1)))
          (hom_lmj_abs_mono ((hlow b hb).2.trans he.le)))
    exact fun h5 => mul_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr he0)).ne' hW0
      (le_antisymm (h4.trans h5.le) (zero_le _))
  rw [h1]
  exact ⟨mul_ne_zero h3 (mul_ne_zero hV0 hV0), ENNReal.mul_ne_top h2 (ENNReal.mul_ne_top hV1 hV1)⟩

end Box

section Final

open Matrix MulOpposite
open scoped RightActions

variable (F : Type*) [Field F] [NumberField F]
  [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

local notation "Pl" => homOhcNumberField F

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
/-- The set S of g ∈ SL₂(𝔸) with g_w ∈ SL₂(𝒪_w) at the finite places and g_w in the box at the
infinite places. -/
def homQhnTestSet : Set (homOhcAdelicGroup Pl) :=
  {g | (∀ v ∈ homQhnInfinite F, g.1 v ∈ homQhnBox (HomOhcCompletion F v)) ∧
    ∀ v ∉ homQhnInfinite F, g.1 v ∈ homRmjUnit Pl v}

variable {F}

/-- **The volume of S**: ∏_{v infinite} dg_v(box) · ∏_w (1 − N(w)⁻²) N(𝔡_w)^{-3/2}. It is finite and
not zero. -/
theorem hom_qhn_test_volume {dg : Measure (homOhcAdelicGroup Pl)}
    (hg : HomQhnTamagawa F dg) :
    dg (homQhnTestSet F) = ((∏' w : HeightOneSpectrum (𝓞 F),
        (1 - (homQhnNorm F w)⁻¹ ^ 2) * homQhnDualVol F w ^ 3 : ℝ≥0) : ℝ≥0∞) *
      ∏ w : InfinitePlace F, homQhnGroup (homQhnDual F (.inl w))
        (homQhnBox (HomOhcCompletion F (.inl w))) ∧
    dg (homQhnTestSet F) ≠ 0 ∧ dg (homQhnTestSet F) ≠ ∞ := by
  classical
  obtain ⟨-, -, h1, h2, h3⟩ := hom_qhn_convergent_all F
  obtain ⟨-, -, s3⟩ := hom_qhn_sets_measurable F
  have h4 : dg (homQhnTestSet F) = _ :=
    hom_qhn_box (S := homRmjUnit Pl) hg subset_rfl
      (B := fun v => homQhnBox (HomOhcCompletion F v)) fun v => hom_qhn_box_measurable
  have h5 : ∏ v ∈ homQhnInfinite F, homQhnGroup (homQhnDual F v)
      (homQhnBox (HomOhcCompletion F v)) = ∏ w : InfinitePlace F,
        homQhnGroup (homQhnDual F (.inl w))
        (homQhnBox (HomOhcCompletion F (.inl w))) := by
    rw [homQhnInfinite, Finset.prod_map]
    rfl
  have h6 : ∏' v, homQhnTail (homRmjUnit Pl) (fun v => homQhnGroup (homQhnDual F v))
      (homQhnInfinite F) v = ∏' w : HeightOneSpectrum (𝓞 F),
        (1 - (homQhnNorm F w)⁻¹ ^ 2) * homQhnDualVol F w ^ 3 := by
    rw [← Sum.inr_injective.tprod_eq]
    · refine tprod_congr fun w => ?_
      have h7 : Sum.inr w ∉ homQhnInfinite F := fun h3 => by
        obtain ⟨w', hw'⟩ := (hom_qhn_infinite_mem F _).mp h3
        exact Sum.inr_ne_inl hw'
      refine (if_neg h7).trans ?_
      rw [(hom_qhn_finite_masses F w).2.2, ENNReal.toNNReal_coe]
    · rintro (w | w) hw
      · exact absurd (if_pos ((hom_qhn_infinite_mem F _).mpr ⟨w, rfl⟩)) hw
      · exact ⟨w, rfl⟩
  refine ⟨by rw [h4, h5, h6], ?_, ?_⟩
  · rw [h4]
    exact mul_ne_zero (ENNReal.coe_ne_zero.mpr h3) (Finset.prod_ne_zero_iff.mpr fun v _ =>
      (hom_qhn_box_mass (homQhnDual F v)).1)
  · rw [h4]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.prod_ne_top fun v _ =>
      (hom_qhn_box_mass (homQhnDual F v)).2)

/-- **`HomRhdNormalized` for T\SL₂ over a number field.** The measure dg = ∏ dg_v and the right
side exp(h_z(g)) dν(y) d_r h of (13.5), for the specified ν, have the same finite positive value on
the explicit set S. -/
theorem hom_qhn_normalized {ρ : ℝ≥0} {ν : Measure (HomOhcAdelicQuadric Pl)}
    {θ : Measure (homQhnIdeles (HomOhcCompletion F))}
    {dg : Measure (homOhcAdelicGroup Pl)}
    (hρ : ρ ≠ 0) (hν : HomQhnNu F ρ ν) (hθ : HomQhnTorusHaar F ρ θ)
    (hg : HomQhnTamagawa F dg) {d : ℝ → homQhnIdeles (HomOhcCompletion F)} (hd : Measurable d)
    (hLd : ∀ a, homQhnLog (HomOhcCompletion F) (d a) = Multiplicative.ofAdd a)
    (hda : ∀ a b, d (a + b) = d a * d b) :
    let m := homRhdMeasure (homQhnTorusMap Pl (hom_rmj_abs_number_field F))
      (homQhnSection Pl (hom_rmj_abs_number_field F)) (homQhnLog (HomOhcCompletion F)) d ν volume
        (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ) (homQhnExponent Pl)
    (dg (homQhnTestSet F) = m (homQhnTestSet F) ∧ m (homQhnTestSet F) ≠ 0 ∧
      m (homQhnTestSet F) ≠ ∞) ∧ HomRhdNormalized dg m := by
  intro m
  obtain ⟨-, -, -, h1⟩ := hom_qhn_right_haar hρ hν hθ hg hd hLd hda
  obtain ⟨-, h2, h3⟩ := hom_qhn_test_volume hg
  have h4 : dg = m := h1
  have h5 : dg (homQhnTestSet F) = m (homQhnTestSet F) ∧ m (homQhnTestSet F) ≠ 0 ∧
      m (homQhnTestSet F) ≠ ∞ := ⟨by rw [← h4], h4 ▸ h2, h4 ▸ h3⟩
  exact ⟨h5, _, h5⟩

/-- **The constant is determined.** With the same θ and dg, the identity (13.5) holds for the
measure a ν only if a = 1. So, for this θ, a factor of ν that is not 1 cannot be omitted or counted
twice. The identity does not determine ρ itself, since θ contains ρ⁻¹. -/
theorem hom_qhn_constant {ρ : ℝ≥0} {ν : Measure (HomOhcAdelicQuadric Pl)}
    {θ : Measure (homQhnIdeles (HomOhcCompletion F))}
    {dg : Measure (homOhcAdelicGroup Pl)}
    (hρ : ρ ≠ 0) (hν : HomQhnNu F ρ ν) (hθ : HomQhnTorusHaar F ρ θ)
    (hg : HomQhnTamagawa F dg) {d : ℝ → homQhnIdeles (HomOhcCompletion F)} (hd : Measurable d)
    (hLd : ∀ a, homQhnLog (HomOhcCompletion F) (d a) = Multiplicative.ofAdd a)
    (hda : ∀ a b, d (a + b) = d a * d b) (a : ℝ≥0) :
    dg = homRhdMeasure (homQhnTorusMap Pl (hom_rmj_abs_number_field F))
      (homQhnSection Pl (hom_rmj_abs_number_field F)) (homQhnLog (HomOhcCompletion F)) d
        ((a : ℝ≥0∞) • ν) volume (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ)
          (homQhnExponent Pl) ↔ a = 1 := by
  obtain ⟨k1, k2, k3, h1⟩ := hom_qhn_right_haar hρ hν hθ hg hd hLd hda
  obtain ⟨n1, n2, -⟩ := hom_qhn_sigma hν hθ hg
  obtain ⟨-, h2, h3⟩ := hom_qhn_test_volume hg
  have h4 : homRhdMeasure (homQhnTorusMap Pl (hom_rmj_abs_number_field F))
      (homQhnSection Pl (hom_rmj_abs_number_field F)) (homQhnLog (HomOhcCompletion F)) d
        ((a : ℝ≥0∞) • ν) volume (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ)
          (homQhnExponent Pl) = (a : ℝ≥0∞) • dg := by
    conv_rhs => rw [h1]
    unfold homRhdMeasure
    haveI : SigmaFinite (homRhdStab (homQhnLog (HomOhcCompletion F)) volume
        (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ) d) := by
      rw [k3]; exact n2
    have h5 := hom_qhn_prod_smul a 1 ν (homRhdStab (homQhnLog (HomOhcCompletion F)) volume
      (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ) d)
    rw [ENNReal.coe_one, one_smul, mul_one] at h5
    rw [h5, Measure.map_smul, withDensity_smul_measure]
  rw [h4]
  constructor
  · intro h
    have h5 := congrArg (fun m => m (homQhnTestSet F)) h
    simp only [Measure.smul_apply, smul_eq_mul] at h5
    have h6 := (ENNReal.mul_left_inj h2 h3).mp ((one_mul _).trans h5)
    exact_mod_cast h6.symm
  · rintro rfl
    rw [ENNReal.coe_one, one_smul]

/-! ### The mass of the quotient of the kernel -/

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
/-- The rational torus T(F) lies in the kernel of Log, by the product formula. -/
theorem hom_qhn_rational_kernel : homQohStab Pl ≤ (homQhnLog (HomOhcCompletion F)).ker.map
    (homQhnTorusMap Pl (hom_rmj_abs_number_field F)) := by
  rintro _ ⟨c, rfl⟩
  have h1 (v) : homLmjAbs (((Units.map ((homOhcNumberField F).emb v).toMonoidHom c :
      (HomOhcCompletion F v)ˣ)) : HomOhcCompletion F v) =
        (homOhcNumberField F).abs v ((homOhcNumberField F).emb v c) :=
    (hom_rmj_abs_number_field F v _).symm
  have h2 : ∀ᶠ v in cofinite, (Units.map ((homOhcNumberField F).emb v).toMonoidHom c :
      (HomOhcCompletion F v)ˣ) ∈ homQhnUnits (HomOhcCompletion F) v := by
    refine ((homOhcNumberField F).finite c c.ne_zero).subset fun v hv h => hv ?_
    exact (h1 v).trans h
  refine ⟨⟨_, h2⟩, ?_, Subtype.ext (funext fun v => Subtype.ext ?_)⟩
  · refine MonoidHom.mem_ker.mpr ?_
    have h3 := hom_ohc_product_log (homOhcNumberField F) c
    have h4 : ∑ᶠ v, Real.log (homLmjAbs (((Units.map ((homOhcNumberField F).emb v).toMonoidHom c :
        (HomOhcCompletion F v)ˣ)) : HomOhcCompletion F v)) = 0 := by
      refine (finsum_congr fun v => ?_).trans h3
      rw [h1]
      rfl
    exact congrArg Multiplicative.ofAdd h4
  · ext i j
    show (homQohTorus (HomOhcCompletion F v) (Units.map ((homOhcNumberField F).emb v).toMonoidHom
      c)).1 i j = (homOhcNumberField F).emb v ((homQohTorus F c).1 i j)
    fin_cases i <;> fin_cases j <;> simp [homQohTorus]

/-- The quotient Q = T(F)\T(𝔸)¹ with a measurable set of representatives s(Q) and an invariant
probability measure π. These data are a hypothesis: the compactness of the norm one idele classes
and a measurable section are not constructed here. No mass is mentioned. -/
structure HomQhnQuotient (Q : Type*) [MeasurableSpace Q] (π : Measure Q)
    (s : Q → (homQhnLog (HomOhcCompletion F)).ker) where
  q : (homQhnLog (HomOhcCompletion F)).ker → Q
  act : (homQhnLog (HomOhcCompletion F)).ker → Q ≃ᵐ Q
  section_measurable : Measurable s
  range_measurable : MeasurableSet (range s)
  right_inverse : Function.RightInverse s q
  translate : ∀ k k', act k' (q k) = q (k * k')
  probability : IsProbabilityMeasure π
  invariant : ∀ k, MeasurePreserving (act k) π π
  quotient : ∀ k k', q k = q k' ↔ ∃ γ ∈ homQohStab Pl,
    γ * homQhnTorusMap Pl (hom_rmj_abs_number_field F) k =
      homQhnTorusMap Pl (hom_rmj_abs_number_field F) k'

/-- **The mass of T(F)\T(𝔸)¹ occurs exactly once.** Let τ be the mass of a set of representatives
for T(F)\T(𝔸)¹, for the measure μ on T(𝔸)¹ given by θ = ρ⁻¹ ∏ λ_v d^×t_v and da. Then τ is finite
and positive, the elements k d(a) σ(y) with k a representative form a fundamental domain for T(F) in
SL₂(𝔸), and on it dg = τ exp(h_z(g)) dπ da dν. -/
theorem hom_qhn_mass {ρ : ℝ≥0} {ν : Measure (HomOhcAdelicQuadric Pl)}
    {θ : Measure (homQhnIdeles (HomOhcCompletion F))}
    {dg : Measure (homOhcAdelicGroup Pl)}
    (hρ : ρ ≠ 0) (hν : HomQhnNu F ρ ν) (hθ : HomQhnTorusHaar F ρ θ)
    (hg : HomQhnTamagawa F dg) {d : ℝ → homQhnIdeles (HomOhcCompletion F)} (hd : Measurable d)
    (hLd : ∀ a, homQhnLog (HomOhcCompletion F) (d a) = Multiplicative.ofAdd a)
    (hda : ∀ a b, d (a + b) = d a * d b) {Q : Type*} [MeasurableSpace Q] {π : Measure Q}
    {s : Q → (homQhnLog (HomOhcCompletion F)).ker} (R : HomQhnQuotient (F := F) Q π s) :
    let ι := homQhnTorusMap Pl (hom_rmj_abs_number_field F)
    let σ := homQhnSection Pl (hom_rmj_abs_number_field F)
    let τ := homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ (range s)
    τ ≠ 0 ∧ τ ≠ ∞ ∧
      IsFundamentalDomain (homQohStab Pl) (homRhdDomain ι σ d s) dg ∧
      dg.restrict (homRhdDomain ι σ d s) = (τ • ((ν.prod volume).prod π).map
        fun w => ι (s w.2) * (ι (d w.1.2) * σ w.1.1)).withDensity
          fun g => ENNReal.ofReal (Real.exp (homQhnExponent Pl g)) := by
  intro ι σ τ
  have hPl : HomRmjModuli Pl := hom_rmj_abs_number_field F
  obtain ⟨k1, k2, k3, h1⟩ := hom_qhn_right_haar hρ hν hθ hg hd hLd hda
  obtain ⟨n1, n2, n3⟩ := hom_qhn_sigma hν hθ hg
  obtain ⟨-, t2, -⟩ := hom_qhn_test_volume hg
  haveI := R.probability
  haveI := hom_rhd_subgroup_mul (homOhcAdelicGroup Pl)
  haveI := hom_rhd_subgroup_inv (homOhcAdelicGroup Pl)
  haveI := hom_rhd_subgroup_mul (homQhnIdeles (HomOhcCompletion F))
  haveI := hom_rhd_subgroup_inv (homQhnIdeles (HomOhcCompletion F))
  haveI := hom_rhd_subgroup_mul (homQhnLog (HomOhcCompletion F)).ker
  haveI := hom_rhd_subgroup_inv (homQhnLog (HomOhcCompletion F)).ker
  let μ := homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ
  have hμ0 : μ ≠ 0 := by
    intro h
    refine t2 ?_
    have h2 : homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ = 0 := h
    rw [h1, homRhdMeasure, homRhdStab, h2]
    simp
  have he := hom_qhn_torus_map_embedding Pl hPl
  let Λ : Subgroup (homQhnLog (HomOhcCompletion F)).ker :=
    (homQohStab Pl).comap (ι.comp (homQhnLog (HomOhcCompletion F)).ker.subtype)
  haveI : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  haveI : Countable Fˣ := Units.ext.countable
  haveI : Countable (homQohStab Pl) := by
    unfold homQohStab
    exact (MonoidHom.rangeRestrict_surjective _).countable
  haveI : Countable Λ := by
    let j : Λ → homQohStab Pl := fun k => ⟨ι k.1.1, k.2⟩
    refine Function.Injective.countable (f := j) fun k k' h => ?_
    exact Subtype.ext (Subtype.ext (he.injective (congrArg Subtype.val h)))
  have hq (k k') : R.q k = R.q k' ↔ ∃ γ ∈ Λ, γ * k = k' := by
    rw [R.quotient]
    constructor
    · rintro ⟨γ, hγ, h⟩
      obtain ⟨k₀, hk₀, rfl⟩ := hom_qhn_rational_kernel hγ
      refine ⟨⟨k₀, hk₀⟩, hγ, Subtype.ext (he.injective ?_)⟩
      rw [← h, Subgroup.coe_mul, map_mul]
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨_, hγ, (map_mul ι _ _).symm⟩
  obtain ⟨m1, m2, m3⟩ := hom_rhd_quotient_mass R.section_measurable R.range_measurable
    R.right_inverse R.translate π R.invariant Λ hq μ
  refine ⟨m3 hμ0, m2, ?_, ?_⟩
  · exact hom_rhd_domain ι he (hom_qhn_adelic_act_measurable Pl)
      (hom_qhn_section_measurable Pl hPl) (hom_qhn_section_act Pl hPl) (hom_qhn_adelic_fiber Pl hPl)
      hom_qhn_log_measurable hd hLd R.range_measurable R.right_inverse hom_qhn_rational_kernel
      R.quotient dg
  · have h2 := hom_rhd_restrict ι he (hom_qhn_adelic_act_measurable Pl)
      (hom_qhn_section_measurable Pl hPl) (hom_qhn_section_act Pl hPl) (hom_qhn_adelic_fiber Pl hPl)
      hom_qhn_log_measurable hd hLd (c := homQhnExponent Pl) ν volume μ R.section_measurable
      R.range_measurable π m1
    conv_lhs => rw [h1]
    exact h2

/-! ### The statement for a number field, and for ℚ -/

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
/-- Log is the homomorphism of the shift (13.2): the character coordinate of #46 satisfies
a(ι(t) g) = a(g) − Log(t). -/
theorem hom_qhn_log_shift (t : homQhnIdeles (HomOhcCompletion F)) (g : homOhcAdelicGroup Pl) :
    homOhcQuadricCharacter Pl (fun _ : Unit => homOhcBase F) ()
        (homQhnTorusMap Pl (hom_rmj_abs_number_field F) t * g) () =
      homOhcQuadricCharacter Pl (fun _ : Unit => homOhcBase F) () g () -
        (homQhnLog (HomOhcCompletion F) t).toAdd := by
  have h1 := (hom_ohc_quadric_torus Pl (homQhnTorusMap Pl (hom_rmj_abs_number_field F) t) g
    fun v => ⟨show (homQohTorus _ (t.1 v)).1 0 1 = 0 by simp [homQohTorus],
      show (homQohTorus _ (t.1 v)).1 1 0 = 0 by simp [homQohTorus]⟩).2
  rw [h1]
  congr 1
  refine finsum_congr fun v => congrArg Real.log ?_
  exact hom_rmj_abs_number_field F v _

/-- **(13.5) for T\SL₂ over a number field F.** Let ρ be the residue of ζ_F at 1, a hypothesis
(`HomQhnResidue`). There are measures ν on U(𝔸), θ on T(𝔸) and dg on SL₂(𝔸), which are the specified
ones, and a homomorphism d that is a section of Log, such that, with μ the measure on
T(𝔸)¹ given by θ and da:

1. dg and μ are right invariant, dg is not zero, and ν satisfies the metric law;
2. `HomRhdNormalized` holds;
3. dg = exp(κ(λ(g))) dν(y) d_r h, where κ(λ(g)) is the exponent of #47. -/
theorem hom_qhn_number_field (F : Type*) [Field F] [NumberField F]
    [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]
    {ρ : ℝ≥0} (hρ : HomQhnResidue F ρ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : V ≃L[ℝ] (Unit ⊕ Unit → ℝ)) :
    ∃ (ν : Measure (HomOhcAdelicQuadric (homOhcNumberField F)))
      (θ : Measure (homQhnIdeles (HomOhcCompletion F)))
      (dg : Measure (homOhcAdelicGroup (homOhcNumberField F)))
      (d : ℝ → homQhnIdeles (HomOhcCompletion F))
      (hLd : ∀ a, homQhnLog (HomOhcCompletion F) (d a) = Multiplicative.ofAdd a),
      HomQhnNu F ρ ν ∧ HomQhnTorusHaar F ρ θ ∧ HomQhnTamagawa F dg ∧ Measurable d ∧
      (∀ a b, d (a + b) = d a * d b) ∧
      let c := fun g => homRmjCanonical b (homQohCoord (homOhcNumberField F) b g)
      let μ := homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ
      let m := homRhdMeasure (homQhnTorusMap (homOhcNumberField F) (hom_rmj_abs_number_field F))
        (homQhnSection (homOhcNumberField F) (hom_rmj_abs_number_field F))
          (homQhnLog (HomOhcCompletion F)) d ν volume μ c
      dg.IsMulRightInvariant ∧ μ.IsMulRightInvariant ∧ dg ≠ 0 ∧
        HomRhdMetric (homQhnAct (homOhcNumberField F)) c ν ∧ HomRhdNormalized dg m ∧ dg = m := by
  haveI : Nonempty (InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)) :=
    (inferInstance : Nonempty (InfinitePlace F)).map Sum.inl
  obtain ⟨⟨ν, hν, -⟩, ⟨θ, hθ, -⟩, ⟨dg, hg, -⟩⟩ := hom_qhn_specified F ρ
  obtain ⟨d, hd, hLd, hda⟩ := hom_qhn_scaling F
  have hc : (fun g => homRmjCanonical b (homQohCoord (homOhcNumberField F) b g)) =
      homQhnExponent (homOhcNumberField F) := funext fun g => hom_rmj_exponent _ b g
  obtain ⟨-, h2, -, h4⟩ := hom_qhn_right_haar hρ.1 hν hθ hg hd hLd hda
  refine ⟨ν, θ, dg, d, hLd, hν, hθ, hg, hd, hda, ?_⟩
  rw [hc]
  exact ⟨(hom_qhn_invariant hθ hg).2, h2, fun h => (hom_qhn_test_volume hg).2.1 (by rw [h]; rfl),
    (hom_qhn_nu_metric hρ.1 hν).2, (hom_qhn_normalized hρ.1 hν hθ hg hd hLd hda).2, h4⟩

/-- **The case F = ℚ, with no hypothesis.** The residue is ρ = 1. -/
theorem hom_qhn_rational [∀ v, MeasurableSpace (HomOhcCompletion ℚ v)]
    [∀ v, BorelSpace (HomOhcCompletion ℚ v)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : V ≃L[ℝ] (Unit ⊕ Unit → ℝ)) :
    ∃ (ν : Measure (HomOhcAdelicQuadric (homOhcNumberField ℚ)))
      (θ : Measure (homQhnIdeles (HomOhcCompletion ℚ)))
      (dg : Measure (homOhcAdelicGroup (homOhcNumberField ℚ)))
      (d : ℝ → homQhnIdeles (HomOhcCompletion ℚ))
      (hLd : ∀ a, homQhnLog (HomOhcCompletion ℚ) (d a) = Multiplicative.ofAdd a),
      HomQhnNu ℚ 1 ν ∧ HomQhnTorusHaar ℚ 1 θ ∧ HomQhnTamagawa ℚ dg ∧ Measurable d ∧
      (∀ a b, d (a + b) = d a * d b) ∧
      let c := fun g => homRmjCanonical b (homQohCoord (homOhcNumberField ℚ) b g)
      let μ := homQhnKernel (homQhnLog (HomOhcCompletion ℚ)) hLd θ
      let m := homRhdMeasure (homQhnTorusMap (homOhcNumberField ℚ) (hom_rmj_abs_number_field ℚ))
        (homQhnSection (homOhcNumberField ℚ) (hom_rmj_abs_number_field ℚ))
          (homQhnLog (HomOhcCompletion ℚ)) d ν volume μ c
      dg.IsMulRightInvariant ∧ μ.IsMulRightInvariant ∧ dg ≠ 0 ∧
        HomRhdMetric (homQhnAct (homOhcNumberField ℚ)) c ν ∧ HomRhdNormalized dg m ∧ dg = m :=
  hom_qhn_number_field ℚ hom_qhn_residue_rat b

end Final

end Manin
