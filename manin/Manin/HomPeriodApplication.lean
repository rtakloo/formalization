import Manin.HomBounded
import Manin.HomBrauerBridge

/-! Corollary 14.6 and its use in (15.1), reduced to Theorem 14.4.

Theorem 14.4 is a statement about sequences of points z_i ∈ U(F), g_i ∈ G(𝔸), at one fixed place.
Corollary 14.6 is an integrated statement, summed over all rational orbits with their Tamagawa
numbers. This file proves the passage from the first to the second, and then replaces the periods
in (15.1) by the mean of the fixed bump, with absolute convergence and a bound uniform in t.

Theorem 14.4, Lemma 13.3, Lemma 14.2, the deletion bound (Corollary 3.4) and the unfolded formula (15.1)
are hypotheses. Corollary 14.6 and Proposition 15.1 are not proved unconditionally. -/

namespace Manin

open Filter MeasureTheory Set Topology
open scoped ENNReal

variable {O Y G W Z S Pl ι : Type*}

/-! ### The inputs -/

/-- Theorem 14.4 for one test function, in its sequential form. `P z y a` is the period
𝒫_z(Ψ; y, a), `h V z g` is m_V(z, g), `iso v z` says that the derived stabilizer at z is strongly
isotropic at v (and G is split there), and `m` is the mean of Ψ. The place is fixed before the
sequence. No uniformity and no integration over orbits is part of this statement. -/
def HomPeriodLimit (act : O → G → Y) (chr : O → G → Z) (iso : Pl → O → Prop)
    (h : S → O → G → ℝ) (P : O → Y → Z → ℝ) (m : ℝ) : Prop :=
  ∀ (v : Pl) (z : ℕ → O) (g : ℕ → G), (∀ i, iso v (z i)) →
    (∀ V, Tendsto (fun i => h V (z i) (g i)) atTop atTop) →
      Tendsto (fun i => P (z i) (act (z i) (g i)) (chr (z i) (g i))) atTop (𝓝 m)

/-- The geometric and volume inputs in the proof of Corollary 14.6. None mentions a period.
`act z g = z·g`, `chr z g = a_z(g)`. `Pl` is the set of good finite places outside S at which G and H
are split; for other places `lang` would be false. `I v` is the set of y with y_v ∈ U(𝔬_v), and `ℓ V` is the
pairing with L_V in the coordinates (u, a). -/
structure HomPeriodInputs [MeasurableSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (ν : Measure Y) (u : Y → W) (act : O → G → Y)
    (chr : O → G → Z) (I : Pl → Set Y) (iso : Pl → O → Prop) (h : S → O → G → ℝ)
    (ℓ : S → (W × Z) →L[ℝ] ℝ) (c : S → Y → ℝ) : Prop where
  /-- Ω_z = z·G(𝔸) is measurable. -/
  orbit : ∀ z, MeasurableSet (range (act z))
  /-- Log_z is onto, so every character coordinate occurs over each point of Ω_z. -/
  lift : ∀ z, ∀ y ∈ range (act z), ∀ a, ∃ g, act z g = y ∧ chr z g = a
  /-- Lang's theorem and smooth lifting: an integral point at v forces the stabilizer to be split
  there. -/
  lang : ∀ v z, ∀ y ∈ range (act z), y ∈ I v → iso v z
  /-- Lemma 14.2, (14.2). -/
  comparison : ∃ K : ℝ, ∀ V z g, |h V z g - (ℓ V (u (act z g), chr z g) + c V (act z g))| ≤ K
  /-- Lemma 14.2, the limit: large values of c_V have small mass, uniformly in the center. -/
  tight : ∀ (r : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ R : ℝ, ∀ t,
    ν {y | u y ∈ Metric.closedBall t r ∧ ∃ V, R < |c V y|} ≤ ε
  /-- Chebotarev and Corollary 3.4: some admissible place loses little mass, uniformly in the
  center. -/
  exhaust : ∀ (r : ℝ) (ε : ℝ≥0∞), 0 < ε → ∃ v, ∀ t,
    ν {y | u y ∈ Metric.closedBall t r ∧ y ∉ I v} ≤ ε

/-! ### From sequences to uniform convergence -/

/-- The contrary sequence argument: at a fixed place the periods are uniformly close to the mean
as soon as all m_V are large. -/
theorem hom_period_uniform {act : O → G → Y} {chr : O → G → Z} {iso : Pl → O → Prop}
    {h : S → O → G → ℝ} {P : O → Y → Z → ℝ} {m : ℝ}
    (hl : HomPeriodLimit act chr iso h P m) (v : Pl) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z g, iso v z → (∀ V, R ≤ h V z g) → |P z (act z g) (chr z g) - m| ≤ ε := by
  by_contra hn
  push_neg at hn
  choose z g hz hV hP using fun n : ℕ => hn n
  have ht := hl v z g hz fun V => tendsto_atTop_mono (fun n => hV n V) tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp ht) ε hε).exists
  rw [Real.dist_eq] at hn
  exact (hP n).not_lt hn

section Mean

variable [MeasurableSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {ν : Measure Y} {u : Y → W} {act : O → G → Y} {chr : O → G → Z}
    {I : Pl → Set Y} {iso : Pl → O → Prop} {h : S → O → G → ℝ} {ℓ : S → (W × Z) →L[ℝ] ℝ}
    {c : S → Y → ℝ} {P : O → Y → Z → ℝ} {m : ℝ} {τ : O → ℝ}

/-- Uniform convergence on the part of the box which is kept: integral at v and with bounded
c_V. -/
theorem hom_period_good [Finite S] (hi : HomPeriodInputs ν u act chr I iso h ℓ c)
    (hl : HomPeriodLimit act chr iso h P m) {l : Filter ι} {t : ι → W × Z}
    (ht : ∀ V, Tendsto (fun i => ℓ V (t i)) l atTop) (v : Pl) (r R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z, ∀ y ∈ range (act z), ∀ a, y ∈ I v → (∀ V, |c V y| ≤ R) →
      ‖(u y, a) - t i‖ ≤ r → |P z y a - m| ≤ ε := by
  obtain ⟨Q, hQ⟩ := hom_period_uniform hl v hε
  obtain ⟨K, hK⟩ := hi.comparison
  have he : ∀ᶠ i in l, ∀ V, Q + K + R + ‖ℓ V‖ * r ≤ ℓ V (t i) :=
    eventually_all.mpr fun V => (ht V).eventually (eventually_ge_atTop _)
  filter_upwards [he] with i hi' z y hy a hv hc ha
  obtain ⟨g, rfl, rfl⟩ := hi.lift z y hy a
  refine hQ z g (hi.lang v z _ hy hv) fun V => ?_
  have h1 := abs_le.mp (hK V z g)
  have h2 := abs_le.mp (hc V)
  have h3 : |ℓ V ((u (act z g), chr z g) - t i)| ≤ ‖ℓ V‖ * r :=
    ((ℓ V).le_opNorm _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  rw [map_sub] at h3
  have h4 := abs_le.mp h3
  have h5 := hi' V
  linarith [h1.1, h2.1, h4.1]

/-- Sum over the orbits with the Tamagawa numbers. The multiplicity bound is all that is used of
Lemma 13.3. -/
theorem hom_orbit_majorant [Countable O] (hΩ : ∀ z, MeasurableSet (range (act z))) {N : ℝ≥0∞}
    (hN : ∀ y, ∑' z, (range (act z)).indicator (fun _ => ENNReal.ofReal (τ z)) y ≤ N)
    {f : O → Y → ℝ≥0∞} {F : Y → ℝ≥0∞} (hF : Measurable F)
    (hf : ∀ z, ∀ y ∈ range (act z), f z y ≤ F y) :
    ∑' z, ENNReal.ofReal (τ z) * ∫⁻ y in range (act z), f z y ∂ν ≤ N * ∫⁻ y, F y ∂ν := by
  calc ∑' z, ENNReal.ofReal (τ z) * ∫⁻ y in range (act z), f z y ∂ν
      ≤ ∑' z, ∫⁻ y, (range (act z)).indicator (fun _ => ENNReal.ofReal (τ z)) y * F y ∂ν := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        have he : (fun y => (range (act z)).indicator (fun _ => ENNReal.ofReal (τ z)) y * F y) =
            (range (act z)).indicator fun y => ENNReal.ofReal (τ z) * F y := by
          funext y
          by_cases hy : y ∈ range (act z) <;> simp only [indicator_of_mem, hy,
            indicator_of_not_mem, not_false_eq_true, zero_mul]
        rw [he, lintegral_indicator (hΩ z), lintegral_const_mul _ hF]
        exact mul_le_mul_left' (setLIntegral_mono hF (hf z)) _
    _ = ∫⁻ y, ∑' z, (range (act z)).indicator (fun _ => ENNReal.ofReal (τ z)) y * F y ∂ν :=
        (lintegral_tsum fun z => ((measurable_const.indicator (hΩ z)).mul hF).aemeasurable).symm
    _ ≤ ∫⁻ y, N * F y ∂ν := lintegral_mono fun y => by
        simp only [ENNReal.tsum_mul_right]
        exact mul_le_mul_right' (hN y) _
    _ = N * ∫⁻ y, F y ∂ν := lintegral_const_mul _ hF

variable [MeasurableSpace W] [BorelSpace W] [MeasurableSpace Z] [BorelSpace Z]
    {da : Measure Z} [da.IsAddHaarMeasure]

omit [MeasurableSpace Y] [NormedSpace ℝ Z] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- At a fixed y the character integral over a box is at most its volume times a bound for the
function, and vanishes unless u(y) is in the projected box. -/
theorem hom_character_box {y : Y} {r : ℝ} {T : W × Z} {f : Z → ℝ≥0∞} {k : ℝ≥0∞}
    (hf : ∀ a, f a ≤ k) (hz : ∀ a, r < ‖(u y, a) - T‖ → f a = 0) :
    ∫⁻ a, f a ∂da ≤
      (u ⁻¹' Metric.closedBall T.1 r).indicator (fun _ => da (Metric.closedBall 0 r) * k) y := by
  by_cases hy : y ∈ u ⁻¹' Metric.closedBall T.1 r
  · rw [indicator_of_mem hy]
    have hm : da (Metric.closedBall T.2 r) = da (Metric.closedBall 0 r) := by
      simpa using Measure.addHaar_closedBall_center da T.2 r
    calc ∫⁻ a, f a ∂da ≤ ∫⁻ a, (Metric.closedBall T.2 r).indicator (fun _ => k) a ∂da := by
          refine lintegral_mono fun a => ?_
          by_cases ha : a ∈ Metric.closedBall T.2 r
          · rw [indicator_of_mem ha]
            exact hf a
          · rw [indicator_of_not_mem ha, hz a]
            rw [Metric.mem_closedBall, dist_eq_norm, not_le] at ha
            exact ha.trans_le (norm_snd_le ((u y, a) - T))
      _ = da (Metric.closedBall 0 r) * k := by
          rw [lintegral_indicator_const measurableSet_closedBall, hm, mul_comm]
  · rw [indicator_of_not_mem hy]
    have h0 : f = 0 := funext fun a => hz a <| by
      rw [mem_preimage, Metric.mem_closedBall, dist_eq_norm, not_le] at hy
      exact hy.trans_le (norm_fst_le ((u y, a) - T))
    simp [h0]

/-- The weighted mean deviation of the periods from m over the box t + B, summed over the rational
orbits: the left side of Corollary 14.6. It is intended for τ ≥ 0, since `ENNReal.ofReal` cuts off
negative values, and for measurable P, since otherwise `∫⁻` is a lower integral. -/
noncomputable def homPeriodDeviation (τ : O → ℝ) (act : O → G → Y) (ν : Measure Y) (da : Measure Z)
    (u : Y → W) (P : O → Y → Z → ℝ) (m : ℝ) (B : Set (W × Z)) (t : W × Z) : ℝ≥0∞ :=
  ∑' z, ENNReal.ofReal (τ z) * ∫⁻ y in range (act z), ∫⁻ a,
    B.indicator (fun _ => ‖P z y a - m‖ₑ) ((u y, a) - t) ∂da ∂ν

/-- Corollary 14.6, reduced to Theorem 14.4 (`hl`), the inputs `hi`, the volume bound (3.1) (`hb`)
and the multiplicity bound from Lemma 13.3 (`hN`). The convergence is along any family t for which
⟨L_V, t⟩ → ∞ for the finitely many V. -/
theorem hom_period_mean [Finite S] [Countable O] [ProperSpace Z]
    (hi : HomPeriodInputs ν u act chr I iso h ℓ c) (hl : HomPeriodLimit act chr iso h P m)
    (hb : VolumeBoxBound ν u) (hu : Measurable u) {N : ℝ≥0∞} (hN' : N ≠ ⊤)
    (hN : ∀ y, ∑' z, (range (act z)).indicator (fun _ => ENNReal.ofReal (τ z)) y ≤ N)
    {C : ℝ} (hC : ∀ z g, |P z (act z g) (chr z g)| ≤ C) {B : Set (W × Z)}
    (hB : Bornology.IsBounded B) {l : Filter ι} {t : ι → W × Z}
    (ht : ∀ V, Tendsto (fun i => ℓ V (t i)) l atTop) :
    Tendsto (fun i => homPeriodDeviation τ act ν da u P m B (t i)) l (𝓝 0) := by
  obtain ⟨r, hr⟩ := hB.subset_closedBall 0
  obtain ⟨M, hM, hvol⟩ := hb r
  set q := da (Metric.closedBall 0 r) with hq
  have hq' : q ≠ ⊤ := (isCompact_closedBall (0 : Z) r).measure_lt_top.ne
  set k := ENNReal.ofReal (C + |m|) with hk
  have hT : N * (q * (M + k * 2)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top hN' (ENNReal.mul_ne_top hq' (ENNReal.add_ne_top.mpr ⟨hM, ?_⟩))
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨n, hn, hnδ⟩ := ENNReal.exists_nnreal_pos_mul_lt hT hδ.ne'
  have hn' : (0 : ℝ≥0∞) < n := by exact_mod_cast hn
  obtain ⟨v, hv⟩ := hi.exhaust r n hn'
  obtain ⟨R, hR⟩ := hi.tight r n hn'
  filter_upwards [hom_period_good hi hl ht v r R (NNReal.coe_pos.mpr hn)] with i hgood
  refine le_trans ?_ hnδ.le
  set T := u ⁻¹' Metric.closedBall (t i).1 r with hTdef
  have hTm : MeasurableSet T := hu measurableSet_closedBall
  let E₁ := {y | u y ∈ Metric.closedBall (t i).1 r ∧ y ∉ I v}
  let E₂ := {y | u y ∈ Metric.closedBall (t i).1 r ∧ ∃ V, R < |c V y|}
  let E := toMeasurable ν (E₁ ∪ E₂)
  have hEm : MeasurableSet E := measurableSet_toMeasurable _ _
  have hE : ν E ≤ n * 2 := by
    rw [measure_toMeasurable, mul_two]
    exact (measure_union_le _ _).trans (add_le_add (hv _) (hR _))
  let F : Y → ℝ≥0∞ := fun y => q * (T.indicator (fun _ => (n : ℝ≥0∞)) y + E.indicator (fun _ => k) y)
  have hFm : Measurable F :=
    ((measurable_const.indicator hTm).add (measurable_const.indicator hEm)).const_mul _
  have hzero (z : O) (y : Y) (a : Z) (ha : r < ‖(u y, a) - t i‖) :
      B.indicator (fun _ => ‖P z y a - m‖ₑ) ((u y, a) - t i) = 0 :=
    indicator_of_not_mem (fun hm => ha.not_le (by simpa using hr hm)) _
  have hF : ∫⁻ y, F y ∂ν ≤ n * (q * (M + k * 2)) := by
    calc ∫⁻ y, F y ∂ν = q * (n * ν T + k * ν E) := by
          rw [lintegral_const_mul _ ((measurable_const.indicator hTm).add
            (measurable_const.indicator hEm)), lintegral_add_left (measurable_const.indicator hTm),
            lintegral_indicator_const hTm, lintegral_indicator_const hEm]
      _ ≤ q * (n * M + k * (n * 2)) := by gcongr; exact hvol _
      _ = n * (q * (M + k * 2)) := by ring
  have hmain := hom_orbit_majorant (ν := ν) (τ := τ) hi.orbit hN (f := fun z y => ∫⁻ a,
    B.indicator (fun _ => ‖P z y a - m‖ₑ) ((u y, a) - t i) ∂da) hFm ?_
  · calc homPeriodDeviation τ act ν da u P m B (t i) ≤ N * ∫⁻ y, F y ∂ν := hmain
      _ ≤ N * (n * (q * (M + k * 2))) := mul_le_mul_left' hF _
      _ = n * (N * (q * (M + k * 2))) := by ring
  intro z y hy
  by_cases hyE : y ∈ E
  · refine (hom_character_box (k := k) (fun a => ?_) (hzero z y)).trans ?_
    · refine (indicator_le_self' (fun _ _ => zero_le _) _).trans ?_
      obtain ⟨g, rfl, rfl⟩ := hi.lift z y hy a
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans (add_le_add_right (hC z g) _))
    · refine (indicator_le_self' (fun _ _ => zero_le _) _).trans ?_
      simp only [F, indicator_of_mem hyE]
      gcongr
      exact le_add_self
  · by_cases hyT : y ∈ T
    · have hyU : y ∉ E₁ ∪ E₂ := fun hm => hyE (subset_toMeasurable _ _ hm)
      have hyI : y ∈ I v := by
        by_contra hc
        exact hyU (Or.inl ⟨hyT, hc⟩)
      have hyc (V : S) : |c V y| ≤ R := by
        by_contra hc
        exact hyU (Or.inr ⟨hyT, V, not_le.mp hc⟩)
      refine (hom_character_box (k := (n : ℝ≥0∞)) (fun a => ?_) (hzero z y)).trans ?_
      · by_cases ha : ‖(u y, a) - t i‖ ≤ r
        · refine (indicator_le_self' (fun _ _ => zero_le _) _).trans ?_
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (hgood z y hy a hyI hyc ha)
        · rw [hzero z y a (not_le.mp ha)]
          exact zero_le _
      · rw [indicator_of_mem hyT]
        simp only [F, indicator_of_mem hyT]
        gcongr
        exact le_self_add
    · refine (hom_character_box (k := ⊤) (fun a => le_top) (hzero z y)).trans ?_
      rw [indicator_of_not_mem hyT]
      exact zero_le _

/-! ### Absolute convergence and the exchange with the test functions -/

omit [NormedSpace ℝ W] [NormedSpace ℝ Z] in
/-- Integrability of a bounded function supported in a translated box, first in the character
coordinates and then on the orbit. -/
theorem hom_box_integrable [ProperSpace Z] {f : Y → Z → ℂ} (hf : Measurable (Function.uncurry f))
    {Ω : Set Y} (hu : Measurable u) {T : W × Z} {r K : ℝ}
    (hb : ν (u ⁻¹' Metric.closedBall T.1 r) ≠ ⊤) (hK : ∀ y ∈ Ω, ∀ a, ‖f y a‖ ≤ K)
    (hz : ∀ y a, r < ‖(u y, a) - T‖ → f y a = 0) :
    (∀ y ∈ Ω, Integrable (f y) da) ∧ IntegrableOn (fun y => ∫ a, f y a ∂da) Ω ν := by
  haveI : SecondCountableTopology Z := inferInstance
  have hq : da (Metric.closedBall 0 r) * ENNReal.ofReal K ≠ ⊤ :=
    ENNReal.mul_ne_top (isCompact_closedBall (0 : Z) r).measure_lt_top.ne ENNReal.ofReal_ne_top
  have hbox (y : Y) (hy : y ∈ Ω) := hom_character_box (da := da) (u := u) (y := y) (r := r) (T := T)
    (f := fun a => ‖f y a‖ₑ) (k := ENNReal.ofReal K)
    (fun a => by
      show ‖f y a‖ₑ ≤ ENNReal.ofReal K
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (hK y hy a))
    (fun a ha => by simp [hz y a ha])
  refine ⟨fun y hy => ⟨(hf.comp measurable_prodMk_left).aestronglyMeasurable, ?_⟩,
    hf.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable, ?_⟩
  · exact ((hbox y hy).trans (indicator_le_self' (fun _ _ => zero_le _) _)).trans_lt hq.lt_top
  · have hTm : MeasurableSet (u ⁻¹' Metric.closedBall T.1 r) := hu measurableSet_closedBall
    calc ∫⁻ y in Ω, ‖∫ a, f y a ∂da‖ₑ ∂ν
        ≤ ∫⁻ y in Ω, (u ⁻¹' Metric.closedBall T.1 r).indicator
            (fun _ => da (Metric.closedBall 0 r) * ENNReal.ofReal K) y ∂ν :=
          setLIntegral_mono (measurable_const.indicator hTm) fun y hy =>
            (enorm_integral_le_lintegral_enorm _).trans (hbox y hy)
      _ ≤ ∫⁻ y, (u ⁻¹' Metric.closedBall T.1 r).indicator
            (fun _ => da (Metric.closedBall 0 r) * ENNReal.ofReal K) y ∂ν :=
          setLIntegral_le_lintegral _ _
      _ < ⊤ := by
          rw [lintegral_indicator_const hTm]
          exact (ENNReal.mul_ne_top hq hb).lt_top

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [BorelSpace Z] [da.IsAddHaarMeasure] in
/-- A finite sum of iterated absolute integrals gives absolute convergence over the orbits. -/
theorem hom_orbit_summable (hτ : ∀ z, 0 ≤ τ z) {f : O → Y → Z → ℂ}
    (hs : ∑' z, ENNReal.ofReal (τ z) * ∫⁻ y in range (act z), ∫⁻ a, ‖f z y a‖ₑ ∂da ∂ν ≠ ⊤) :
    Summable (fun z => (τ z : ℂ) * ∫ y in range (act z), ∫ a, f z y a ∂da ∂ν) ∧
      ‖∑' z, (τ z : ℂ) * ∫ y in range (act z), ∫ a, f z y a ∂da ∂ν‖ ≤
        (∑' z, ENNReal.ofReal (τ z) *
          ∫⁻ y in range (act z), ∫⁻ a, ‖f z y a‖ₑ ∂da ∂ν).toReal := by
  have hle (z : O) : ‖(τ z : ℂ) * ∫ y in range (act z), ∫ a, f z y a ∂da ∂ν‖ ≤
      (ENNReal.ofReal (τ z) * ∫⁻ y in range (act z), ∫⁻ a, ‖f z y a‖ₑ ∂da ∂ν).toReal := by
    rw [← toReal_enorm]
    refine ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hs z) ?_
    rw [enorm_mul, ← ofReal_norm_eq_enorm (τ z : ℂ), Complex.norm_real,
      Real.norm_of_nonneg (hτ z)]
    exact mul_le_mul_left' ((enorm_integral_le_lintegral_enorm _).trans
      (lintegral_mono fun y => enorm_integral_le_lintegral_enorm _)) _
  have hs' := ENNReal.summable_toReal hs
  refine ⟨Summable.of_norm_bounded _ hs' hle, ?_⟩
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hs)]
  exact tsum_of_norm_bounded hs'.hasSum hle

omit [NormedSpace ℝ W] [NormedSpace ℝ Z] in
/-- A bounded family of functions supported in one translated box gives an absolutely convergent
orbit sum, with a bound independent of the center. -/
theorem hom_orbit_box_bound [Countable O] [ProperSpace Z]
    (hΩ : ∀ z, MeasurableSet (range (act z))) (hτ : ∀ z, 0 ≤ τ z) (hb : VolumeBoxBound ν u)
    (hu : Measurable u) {N : ℝ≥0∞} (hN' : N ≠ ⊤)
    (hN : ∀ y, ∑' z, (range (act z)).indicator (fun _ => ENNReal.ofReal (τ z)) y ≤ N) (r K : ℝ) :
    ∃ L : ℝ, ∀ (T : W × Z) (f : O → Y → Z → ℂ), (∀ z, ∀ y ∈ range (act z), ∀ a, ‖f z y a‖ ≤ K) →
      (∀ z y a, r < ‖(u y, a) - T‖ → f z y a = 0) →
      Summable (fun z => (τ z : ℂ) * ∫ y in range (act z), ∫ a, f z y a ∂da ∂ν) ∧
        ‖∑' z, (τ z : ℂ) * ∫ y in range (act z), ∫ a, f z y a ∂da ∂ν‖ ≤ L := by
  obtain ⟨M, hM, hvol⟩ := hb r
  set q := da (Metric.closedBall 0 r) * ENNReal.ofReal K with hqdef
  have hq : q ≠ ⊤ :=
    ENNReal.mul_ne_top (isCompact_closedBall (0 : Z) r).measure_lt_top.ne ENNReal.ofReal_ne_top
  have hL : N * (q * M) ≠ ⊤ := ENNReal.mul_ne_top hN' (ENNReal.mul_ne_top hq hM)
  refine ⟨(N * (q * M)).toReal, fun T f hK hz => ?_⟩
  have hTm : MeasurableSet (u ⁻¹' Metric.closedBall T.1 r) := hu measurableSet_closedBall
  have hle : ∑' z, ENNReal.ofReal (τ z) * ∫⁻ y in range (act z), ∫⁻ a, ‖f z y a‖ₑ ∂da ∂ν ≤
      N * (q * M) := by
    refine (hom_orbit_majorant hΩ hN (measurable_const.indicator hTm) fun z y hy =>
      hom_character_box (r := r) (T := T) (k := ENNReal.ofReal K) (fun a => ?_)
        fun a ha => by simp [hz z y a ha]).trans ?_
    · rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (hK z y hy a)
    · rw [lintegral_indicator_const hTm]
      gcongr
      exact hvol _
  obtain ⟨h1, h2⟩ := hom_orbit_summable hτ (ne_top_of_le_ne_top hL hle)
  exact ⟨h1, h2.trans (ENNReal.toReal_mono hL hle)⟩

/-- Replacement of the periods by their mean inside a sum tested against bounded functions `θ i`
supported in translated boxes. The sum and both integrals converge absolutely, and the error tends
to zero. -/
theorem hom_period_replace [Finite S] [Countable O] [ProperSpace Z]
    (hi : HomPeriodInputs ν u act chr I iso h ℓ c) (hl : HomPeriodLimit act chr iso h P m)
    (hb : VolumeBoxBound ν u) (hu : Measurable u) (hτ : ∀ z, 0 ≤ τ z) {N : ℝ≥0∞} (hN' : N ≠ ⊤)
    (hN : ∀ y, ∑' z, (range (act z)).indicator (fun _ => ENNReal.ofReal (τ z)) y ≤ N)
    (hP : ∀ z, Measurable (Function.uncurry (P z)))
    {C : ℝ} (hC : ∀ z g, |P z (act z g) (chr z g)| ≤ C) {l : Filter ι} {t : ι → W × Z}
    (ht : ∀ V, Tendsto (fun i => ℓ V (t i)) l atTop) {θ : ι → Y → Z → ℂ} {r K : ℝ}
    (hθ : ∀ i, Measurable (Function.uncurry (θ i))) (hK : ∀ i y a, ‖θ i y a‖ ≤ K)
    (hz : ∀ i y a, r < ‖(u y, a) - t i‖ → θ i y a = 0) :
    Tendsto (fun i => ∑' z, (τ z : ℂ) * ∫ y in range (act z), ∫ a, θ i y a * P z y a ∂da ∂ν -
      (m : ℂ) * ∑' z, (τ z : ℂ) * ∫ y in range (act z), ∫ a, θ i y a ∂da ∂ν) l (𝓝 0) := by
  have hPC (z : O) (y : Y) (hy : y ∈ range (act z)) (a : Z) : |P z y a| ≤ C := by
    obtain ⟨g, rfl, rfl⟩ := hi.lift z y hy a
    exact hC z g
  obtain ⟨L₁, hL₁⟩ := hom_orbit_box_bound (da := da) hi.orbit hτ hb hu hN' hN r (K * C)
  obtain ⟨L₂, hL₂⟩ := hom_orbit_box_bound (da := da) hi.orbit hτ hb hu hN' hN r K
  obtain ⟨M, hM, hvol⟩ := hb r
  have hb1 (i : ι) (z : O) (y : Y) (hy : y ∈ range (act z)) (a : Z) :
      ‖θ i y a * P z y a‖ ≤ K * C := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hK i y a) (hPC z y hy a) (abs_nonneg _) ((norm_nonneg _).trans (hK i y a))
  have hdev := hom_period_mean (da := da) hi hl hb hu hN' hN hC
    (Metric.isBounded_closedBall (x := (0 : W × Z)) (r := r)) ht
  have hdev' : Tendsto (fun i => (ENNReal.ofReal K *
      homPeriodDeviation τ act ν da u P m (Metric.closedBall 0 r) (t i)).toReal) l (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) hdev (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at this
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    rw [ENNReal.toReal_zero] at h2
    exact h2
  refine squeeze_zero_norm' ?_ hdev'
  filter_upwards [hdev.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with i hfin
  have hfin' : ENNReal.ofReal K *
      homPeriodDeviation τ act ν da u P m (Metric.closedBall 0 r) (t i) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have hs1 := (hL₁ (t i) (fun z y a => θ i y a * P z y a) (hb1 i)
    fun z y a ha => by simp [hz i y a ha]).1
  have hs2 := (hL₂ (t i) (fun _ => θ i) (fun z y _ a => hK i y a) fun _ => hz i).1
  have hterm (z : O) : (τ z : ℂ) * ∫ y in range (act z), ∫ a, θ i y a * P z y a ∂da ∂ν -
      (m : ℂ) * ((τ z : ℂ) * ∫ y in range (act z), ∫ a, θ i y a ∂da ∂ν) =
      (τ z : ℂ) * ∫ y in range (act z), ∫ a, θ i y a * ((P z y a - m : ℝ) : ℂ) ∂da ∂ν := by
    have hbi := ne_top_of_le_ne_top hM (hvol (t i).1)
    obtain ⟨a1, o1⟩ := hom_box_integrable (da := da) (ν := ν) (f := fun y a => θ i y a * P z y a)
      ((hθ i).mul (Complex.measurable_ofReal.comp (hP z))) hu hbi (hb1 i z)
      (fun y a ha => by simp [hz i y a ha])
    obtain ⟨a2, o2⟩ := hom_box_integrable (da := da) (ν := ν) (hθ i) hu hbi
      (fun y _ a => hK i y a) (hz i)
    rw [mul_left_comm, ← mul_sub, ← integral_const_mul, ← integral_sub o1 (o2.const_mul _)]
    congr 1
    refine setIntegral_congr_fun (hi.orbit z) fun y hy => ?_
    beta_reduce
    rw [← integral_const_mul, ← integral_sub (a1 y hy) ((a2 y hy).const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    push_cast
    ring
  rw [← tsum_mul_left, ← hs1.tsum_sub (hs2.mul_left _)]
  simp only [hterm]
  have hle : ∑' z, ENNReal.ofReal (τ z) * ∫⁻ y in range (act z), ∫⁻ a,
      ‖θ i y a * ((P z y a - m : ℝ) : ℂ)‖ₑ ∂da ∂ν ≤
      ENNReal.ofReal K * homPeriodDeviation τ act ν da u P m (Metric.closedBall 0 r) (t i) := by
    rw [homPeriodDeviation, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [mul_left_comm, ← lintegral_const_mul' (ENNReal.ofReal K) _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_left' (lintegral_mono fun y => ?_) _
    rw [← lintegral_const_mul' (ENNReal.ofReal K) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun a => ?_
    by_cases ha : ‖(u y, a) - t i‖ ≤ r
    · rw [indicator_of_mem (by simpa using ha), enorm_mul, ← ofReal_norm_eq_enorm (θ i y a),
        ← ofReal_norm_eq_enorm (((P z y a - m : ℝ) : ℂ)), Complex.norm_real,
        ofReal_norm_eq_enorm (P z y a - m)]
      exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (hK i y a)) _
    · simp [hz i y a (not_le.mp ha)]
  exact (hom_orbit_summable hτ (ne_top_of_le_ne_top hfin' hle)).2.trans
    (ENNReal.toReal_mono hfin' hle)

end Mean

/-! ### The period as a function of (y, a) -/

/-- The function 𝒫_z(Ψ; y, a) exists: the period of Ψ along any lift g of (y, a), for any section
of the kernel quotient. A bound for Ψ bounds it. -/
theorem hom_period_function {G H Y A Q : Type*} [Group G] [Group H] [AddCommGroup A]
    [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSpace Q] (ι : H →* G)
    (L : H →* Multiplicative A) {y : G → Y} {a : G → A}
    (hy : ∀ g g', y g' = y g ↔ ∃ h, ι h * g = g') (hs : ∀ h g, a (ι h * g) = a g - (L h).toAdd)
    {q : L.ker → Q} {s : Q → L.ker} {T : L.ker → Q ≃ᵐ Q} (hs₁ : Function.RightInverse s q)
    (hT : ∀ h k, T k (q h) = q (h * k)) {π : Measure Q} [IsProbabilityMeasure π]
    (hπ : ∀ k, MeasurePreserving (T k) π π) (hm : Measurable fun x => ι (s x).val)
    {Ψ : G → ℝ} (hΨm : Measurable Ψ) {C : ℝ} (hC : ∀ g, ‖Ψ g‖ ≤ C)
    (hΨ : ∀ h h', q h = q h' → ∀ g, Ψ (ι h.val * g) = Ψ (ι h'.val * g)) :
    ∃ P : Y → A → ℝ, (∀ g, P (y g) (a g) = homPeriod ι L π s Ψ g) ∧
      ∀ g, |P (y g) (a g)| ≤ C := by
  classical
  let P : Y → A → ℝ := fun w b =>
    if hg : ∃ g, y g = w ∧ a g = b then homPeriod ι L π s Ψ hg.choose else 0
  have hP (g : G) : P (y g) (a g) = homPeriod ι L π s Ψ g := by
    have hg : ∃ g', y g' = y g ∧ a g' = a g := ⟨g, rfl, rfl⟩
    simp only [P, dif_pos hg]
    exact hom_period_eq ι L hy hs hs₁ hs₁ hT hπ hg.choose_spec.1 hg.choose_spec.2 hΨ
  refine ⟨P, hP, fun g => ?_⟩
  rw [hP]
  exact ((hom_period_bounded ι L π s hm hΨm hC).2 g).2

/-! ### The smoothed sum (15.1) -/

section Adelic

variable {A E K BU BX : Type*} {PP : Type*} [Fintype BU] [AddCommGroup BU] [Fintype BX]
    [AddCommGroup BX] [MeasurableSpace A] [TopologicalSpace A] [CompactSpace A]
    [OpensMeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [BorelSpace Z] {r : ℕ}
    {D : CountingData PP A (E →L[ℝ] ℝ)} {C : Set E} {dt : Measure (E →L[ℝ] ℝ)}
    {ω : Measure A} {evU : BU → Y → ℂ} {evX : BX → A → ℂ} {j : BX →+ BU}
    (H : AdelicData D C dt ω evX Y Z r)

/-- The right side of (15.1), with the periods `P z y a` still present. -/
noncomputable def homPeriodSum (τ : O → ℝ) (act : O → G → Y) (P : O → Y → Z → ℝ) (φ : A → ℂ)
    (g : (E →L[ℝ] ℝ) → ℝ) (t : E →L[ℝ] ℝ) : ℂ :=
  ∑' z, (τ z : ℂ) * ∫ y in range (act z), ∫ a,
    φ (H.ξ y) * (g (H.chart.symm ((H.u y, a) - H.chart t)) : ℂ) * P z y a ∂H.da ∂H.ν

/-- The pairing with a class of E in the height coordinates (u, a). -/
noncomputable def homClassPairing (L : E) : ((Fin r → ℝ) × Z) →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ L).comp (H.chart.symm : ((Fin r → ℝ) × Z) →L[ℝ] (E →L[ℝ] ℝ))

omit [CompactSpace A] [OpensMeasurableSpace A] [BorelSpace Z] in
theorem hom_class_pairing (L : E) (t : E →L[ℝ] ℝ) : homClassPairing H L (H.chart t) = t L := by
  simp [homClassPairing]

omit [Fintype BX] [MeasurableSpace A] [CompactSpace A] [OpensMeasurableSpace A] in
/-- The multiplicity bound in the proof of Corollary 14.6, from the identity (13.6) supplied as
`horb`: at most #Br_U. -/
theorem hom_orbit_multiplicity {Ω : O → Set Y} {ξ : Y → A} (h : HomBrauerBridge evU evX ξ j)
    {τ : O → ℝ} (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (Ω z).indicator (fun _ => (τ z : ℂ)) y) (∑ b, evU b y)) (y : Y) :
    ∑' z, (Ω z).indicator (fun _ => ENNReal.ofReal (τ z)) y ≤ (Fintype.card BU : ℝ≥0∞) := by
  have hr := Complex.hasSum_re (horb y)
  have he : (fun z => ((Ω z).indicator (fun _ => (τ z : ℂ)) y).re) =
      fun z => (Ω z).indicator (fun _ => τ z) y := by
    funext z
    by_cases hy : y ∈ Ω z <;> simp [hy]
  rw [he] at hr
  have h0 (z : O) : 0 ≤ (Ω z).indicator (fun _ => τ z) y := indicator_nonneg (fun _ _ => hτ z) y
  have hc (z : O) : (Ω z).indicator (fun _ => ENNReal.ofReal (τ z)) y =
      ENNReal.ofReal ((Ω z).indicator (fun _ => τ z) y) := by
    by_cases hy : y ∈ Ω z <;> simp [hy]
  simp only [hc]
  rw [← ENNReal.ofReal_tsum_of_nonneg h0 hr.summable, hr.tsum_eq,
    ← ENNReal.ofReal_natCast (Fintype.card BU)]
  refine ENNReal.ofReal_le_ofReal ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
  simp [hom_brauer_norm h]

variable {act : O → G → Y} {chr : O → G → Z} {I : Pl → Set Y} {iso : Pl → O → Prop}
    {h : S → O → G → ℝ} {L : S → E} {c : S → Y → ℝ} {P : O → Y → Z → ℝ} {m : ℝ} {τ : O → ℝ}
    {φ : A → ℂ} {g : (E →L[ℝ] ℝ) → ℝ}

omit [MeasurableSpace A] [MeasurableSpace (E →L[ℝ] ℝ)] [OpensMeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z] [BorelSpace Z] in
/-- The height test is bounded and supported in one translated box. -/
theorem hom_test_box (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin r → ℝ) × Z)) (ξ : Y → A) (u : Y → Fin r → ℝ)
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ R K : ℝ, (∀ (t : (Fin r → ℝ) × Z) y a, ‖φ (ξ y) * (g (e.symm ((u y, a) - t)) : ℂ)‖ ≤ K) ∧
      ∀ (t : (Fin r → ℝ) × Z) y a, R < ‖(u y, a) - t‖ →
        φ (ξ y) * (g (e.symm ((u y, a) - t)) : ℂ) = 0 := by
  obtain ⟨K₁, h1⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  obtain ⟨K₂, h2⟩ := hc.exists_bound_of_continuous hg
  have hk : IsCompact (tsupport (g ∘ e.symm)) := hc.comp_homeomorph e.symm.toHomeomorph
  obtain ⟨R, hR⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨R, K₁ * K₂, fun t y a => ?_, fun t y a ha => ?_⟩
  · rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (h1 _ (mem_univ _)) (h2 _) (norm_nonneg _)
      ((norm_nonneg _).trans (h1 (ξ y) (mem_univ _)))
  · have h0 : g (e.symm ((u y, a) - t)) = 0 := by
      by_contra hne
      exact ha.not_le (hR _ (subset_closure hne))
    rw [h0, Complex.ofReal_zero, mul_zero]

omit [CompactSpace A] in
theorem hom_test_measurable [FiniteDimensional ℝ Z] (hφ : Continuous φ) (hg : Continuous g)
    (t : (Fin r → ℝ) × Z) : Measurable (Function.uncurry fun (y : Y) (a : Z) =>
      φ (H.ξ y) * (g (H.chart.symm ((H.u y, a) - t)) : ℂ)) := by
  haveI : ProperSpace Z := FiniteDimensional.proper_real Z
  haveI : SecondCountableTopology Z := inferInstance
  have h1 : Measurable fun p : Y × Z => ((H.u p.1, p.2) : (Fin r → ℝ) × Z) :=
    (H.measurable_u.comp measurable_fst).prodMk measurable_snd
  have h2 : Continuous fun x : (Fin r → ℝ) × Z => (g (H.chart.symm (x - t)) : ℂ) :=
    Complex.continuous_ofReal.comp
      (hg.comp (H.chart.symm.continuous.comp (continuous_id.sub continuous_const)))
  exact (hφ.measurable.comp (H.measurable_ξ.comp measurable_fst)).mul (h2.measurable.comp h1)

omit [CompactSpace A] [OpensMeasurableSpace A] in
/-- With the periods equal to one, (15.1) is the orbit sum with ψ_D: the character coordinates are
integrated out, by invariance of da. -/
theorem hom_period_sum_one [FiniteDimensional ℝ Z] (φ : A → ℂ) (g : (E →L[ℝ] ℝ) → ℝ)
    (t : E →L[ℝ] ℝ) :
    homPeriodSum H τ act (fun _ _ _ => 1) φ g t =
      homOrbitSum H τ (fun z => range (act z)) φ g t := by
  letI := H.haar_da
  haveI : ProperSpace Z := FiniteDimensional.proper_real Z
  haveI : SecondCountableTopology Z := inferInstance
  simp only [homPeriodSum, homOrbitSum, Complex.ofReal_one, mul_one]
  congr 1
  funext z
  congr 2
  funext y
  rw [integral_const_mul, integral_complex_ofReal, heightMarginal]
  congr 2
  exact integral_sub_right_eq_self
    (fun a => g (H.chart.symm (H.u y - (H.chart t).1, a))) (H.chart t).2

/-- Absolute convergence of (15.1) for bounded measurable periods: both integrals and the sum over
the orbits, with a bound independent of t. This is the first assertion of Proposition 15.1 for the
right side of (15.1). -/
theorem hom_period_sum_bounded [Countable O] [FiniteDimensional ℝ Z]
    (hi : HomPeriodInputs H.ν H.u act chr I iso h (fun V => homClassPairing H (L V)) c)
    (hb : HomBrauerBridge evU evX H.ξ j) (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    (hP : ∀ z, Measurable (Function.uncurry (P z)))
    {M : ℝ} (hM : ∀ z g, |P z (act z g) (chr z g)| ≤ M)
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ N : ℝ, ∀ t, (∀ z, (∀ y ∈ range (act z), Integrable (fun a =>
          φ (H.ξ y) * (g (H.chart.symm ((H.u y, a) - H.chart t)) : ℂ) * P z y a) H.da) ∧
        IntegrableOn (fun y => ∫ a,
          φ (H.ξ y) * (g (H.chart.symm ((H.u y, a) - H.chart t)) : ℂ) * P z y a ∂H.da)
          (range (act z)) H.ν) ∧
      Summable (fun z => (τ z : ℂ) * ∫ y in range (act z), ∫ a,
        φ (H.ξ y) * (g (H.chart.symm ((H.u y, a) - H.chart t)) : ℂ) * P z y a ∂H.da ∂H.ν) ∧
      ‖homPeriodSum H τ act P φ g t‖ ≤ N := by
  letI := H.haar_da
  haveI : ProperSpace Z := FiniteDimensional.proper_real Z
  obtain ⟨R, K, hK, hz⟩ := hom_test_box H.chart H.ξ H.u hφ hg hc
  obtain ⟨N, hN⟩ := hom_orbit_box_bound (da := H.da) hi.orbit hτ H.bounded H.measurable_u
    (ENNReal.natCast_ne_top _) (hom_orbit_multiplicity hb hτ horb) R (K * M)
  have hle (t : E →L[ℝ] ℝ) (z : O) (y : Y) (hy : y ∈ range (act z)) (a : Z) :
      ‖φ (H.ξ y) * (g (H.chart.symm ((H.u y, a) - H.chart t)) : ℂ) * P z y a‖ ≤ K * M := by
    obtain ⟨k, rfl, rfl⟩ := hi.lift z y hy a
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (hK _ _ _) (hM z k) (abs_nonneg _)
      ((norm_nonneg _).trans (hK (H.chart t) (act z k) (chr z k)))
  have h0 (t : E →L[ℝ] ℝ) (z : O) (y : Y) (a : Z) (ha : R < ‖(H.u y, a) - H.chart t‖) :
      φ (H.ξ y) * (g (H.chart.symm ((H.u y, a) - H.chart t)) : ℂ) * P z y a = 0 := by
    rw [hz _ y a ha, zero_mul]
  refine ⟨N, fun t => ⟨fun z => ?_, hN (H.chart t) _ (hle t) (h0 t)⟩⟩
  obtain ⟨M', hM', hvol⟩ := H.bounded R
  exact hom_box_integrable (da := H.da)
    ((hom_test_measurable H hφ hg (H.chart t)).mul (Complex.measurable_ofReal.comp (hP z)))
    H.measurable_u (ne_top_of_le_ne_top hM' (hvol (H.chart t).1)) (hle t z) (h0 t z)

/-- Replacement of the periods in (15.1) by their mean, for one test function on [G], as
⟨L, t⟩ → ∞ for every nonzero L in the effective cone. -/
theorem hom_period_sum_replace [Finite S] [Countable O] [FiniteDimensional ℝ Z]
    (hi : HomPeriodInputs H.ν H.u act chr I iso h (fun V => homClassPairing H (L V)) c)
    (hL : ∀ V, L V ∈ C ∧ L V ≠ 0) (hl : HomPeriodLimit act chr iso h P m)
    (hb : HomBrauerBridge evU evX H.ξ j) (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    (hP : ∀ z, Measurable (Function.uncurry (P z)))
    {M : ℝ} (hM : ∀ z g, |P z (act z g) (chr z g)| ≤ M)
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun t => homPeriodSum H τ act P φ g t -
      (m : ℂ) * homOrbitSum H τ (fun z => range (act z)) φ g t) (deepFilter C) (𝓝 0) := by
  letI := H.haar_da
  haveI : ProperSpace Z := FiniteDimensional.proper_real Z
  obtain ⟨R, K, hK, hz⟩ := hom_test_box H.chart H.ξ H.u hφ hg hc
  have ht (V : S) : Tendsto (fun t => homClassPairing H (L V) (H.chart t)) (deepFilter C) atTop := by
    simp only [hom_class_pairing]
    exact tendsto_deepFilter_iff.mp tendsto_id (L V) (hL V).1 (hL V).2
  have hr := hom_period_replace (da := H.da) hi hl H.bounded H.measurable_u hτ
    (ENNReal.natCast_ne_top _) (hom_orbit_multiplicity hb hτ horb) hP hM ht
    (fun t => hom_test_measurable H hφ hg (H.chart t)) (fun t => hK (H.chart t))
    (fun t => hz (H.chart t))
  refine hr.congr fun t => ?_
  rw [← hom_period_sum_one H φ g t]
  simp only [homPeriodSum, Complex.ofReal_one, mul_one]

/-- The hypothesis `hp` of `hom_brauer_bumpError`, for every fixed bump μ. `P μ` is the period
function of Ψ_μ and `mean μ` its mean over [G]. The hypothesis `hu` is the unfolded identity (15.1),
with the periods present. -/
theorem hom_period_bumpError [Finite S] [Countable O] [FiniteDimensional ℝ Z] [TopologicalSpace K]
    [Monoid K] [MeasurableSpace K] {κ : (E →L[ℝ] ℝ) →L[ℝ] ℝ} (F : SmoothingFamily D κ K)
    (hi : HomPeriodInputs H.ν H.u act chr I iso h (fun V => homClassPairing H (L V)) c)
    (hL : ∀ V, L V ∈ C ∧ L V ≠ 0) (hb : HomBrauerBridge evU evX H.ξ j) (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    {P : Measure K → O → Y → Z → ℝ} {mean : Measure K → ℝ}
    (hl : ∀ μ ∈ F.bumps, HomPeriodLimit act chr iso h (P μ) (mean μ))
    (hm : ∀ μ ∈ F.bumps, mean μ = 1)
    (hP : ∀ μ ∈ F.bumps, ∀ z, Measurable (Function.uncurry (P μ z)))
    (hM : ∀ μ ∈ F.bumps, ∃ M, ∀ z g, |P μ z (act z g) (chr z g)| ≤ M)
    (hu : ∀ μ ∈ F.bumps, ∀ (φ : A → ℂ) (g : (E →L[ℝ] ℝ) → ℝ), Continuous φ → Continuous g →
      HasCompactSupport g → ∀ t, ∫ k, transportedSum κ F.h F.orbit φ g t k ∂μ =
        homPeriodSum H τ act (P μ) φ g t) :
    BumpError F (deepFilter C) id (homOrbitSum H τ fun z => range (act z)) := by
  intro μ hμ φ g hφ hg hc
  obtain ⟨M, hM⟩ := hM μ hμ
  have hr := hom_period_sum_replace H hi hL (hl μ hμ) hb hτ horb (hP μ hμ) hM hφ hg hc
  rw [hm μ hμ] at hr
  simpa only [id, hu μ hμ φ g hφ hg hc, Complex.ofReal_one, one_mul] using hr

/-- The estimate (4.7) in case (H), from the unfolded identity (15.1), Theorem 14.4 for each bump,
and the inputs of §§3, 13 and 14. In contrast to `hom_brauer_bumpError`, no replacement of periods
is assumed. -/
theorem hom_period_comparison [Finite S] [Countable O] [FiniteDimensional ℝ Z] [TopologicalSpace K]
    [Monoid K] [MeasurableSpace K] {κ : (E →L[ℝ] ℝ) →L[ℝ] ℝ} (F : SmoothingFamily D κ K)
    (hi : HomPeriodInputs H.ν H.u act chr I iso h (fun V => homClassPairing H (L V)) c)
    (hL : ∀ V, L V ∈ C ∧ L V ≠ 0) (hb : HomBrauerBridge evU evX H.ξ j) (hx : H.index = 1)
    (hr : HomRamifiedLimit evU j H.ν H.ξ H.u) (hτ : ∀ z, 0 ≤ τ z)
    (horb : ∀ y, HasSum (fun z => (range (act z)).indicator (fun _ => (τ z : ℂ)) y)
      (∑ b, evU b y))
    {P : Measure K → O → Y → Z → ℝ} {mean : Measure K → ℝ}
    (hl : ∀ μ ∈ F.bumps, HomPeriodLimit act chr iso h (P μ) (mean μ))
    (hm : ∀ μ ∈ F.bumps, mean μ = 1)
    (hP : ∀ μ ∈ F.bumps, ∀ z, Measurable (Function.uncurry (P μ z)))
    (hM : ∀ μ ∈ F.bumps, ∃ M, ∀ z g, |P μ z (act z g) (chr z g)| ≤ M)
    (hu : ∀ μ ∈ F.bumps, ∀ (φ : A → ℂ) (g : (E →L[ℝ] ℝ) → ℝ), Continuous φ → Continuous g →
      HasCompactSupport g → ∀ t, ∫ k, transportedSum κ F.h F.orbit φ g t k ∂μ =
        homPeriodSum H τ act (P μ) φ g t) :
    BumpError F (deepFilter C) id (comparisonMean H) :=
  hom_brauer_bumpError H F hb hx hr hτ hi.orbit horb
    (hom_period_bumpError H F hi hL hb hτ horb hl hm hP hM hu)

end Adelic

/-! ### An example with nonconstant periods

One orbit, G = ℝ × ℝ, orbit coordinate u the first variable, character coordinate the second. The
period is min(1, exp(−u)), with limit 0. The defect c is zero. -/

section Example

/-- The inputs hold in the example. -/
theorem hom_period_example_inputs :
    HomPeriodInputs (volume : Measure ℝ) (id : ℝ → ℝ) (fun _ : Unit => (Prod.fst : ℝ × ℝ → ℝ))
      (fun _ => Prod.snd) (fun _ : Unit => univ) (fun _ _ => True) (fun _ : Unit => fun _ => Prod.fst)
      (fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ) (fun _ _ => 0) where
  orbit _ := by rw [Prod.fst_surjective.range_eq]; exact MeasurableSet.univ
  lift _ y _ a := ⟨(y, a), rfl, rfl⟩
  lang _ _ _ _ _ := trivial
  comparison := ⟨0, fun _ _ _ => by simp⟩
  tight _ _ _ := ⟨0, fun t => by simp⟩
  exhaust _ _ _ := ⟨(), fun t => by simp⟩

/-- The sequential limit holds in the example. -/
theorem hom_period_example_limit :
    HomPeriodLimit (fun _ : Unit => (Prod.fst : ℝ × ℝ → ℝ)) (fun _ => Prod.snd)
      (fun (_ : Unit) _ => True) (fun _ : Unit => fun _ => Prod.fst)
      (fun _ y _ => min 1 (Real.exp (-y))) 0 := by
  intro _ z g _ hg
  have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero).comp (hg ())
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).min h1

/-- The conclusion of `hom_period_mean` in the example, with every hypothesis discharged. -/
theorem hom_period_example_mean :
    Tendsto (fun x : ℝ => homPeriodDeviation (fun _ : Unit => 1)
      (fun _ : Unit => (Prod.fst : ℝ × ℝ → ℝ)) (volume : Measure ℝ) (volume : Measure ℝ) id
      (fun _ y _ => min 1 (Real.exp (-y))) 0 (Metric.closedBall 0 1) (x, (0 : ℝ))) atTop (𝓝 0) := by
  refine hom_period_mean (N := 1) (C := 1) (t := fun x : ℝ => (x, (0 : ℝ))) hom_period_example_inputs hom_period_example_limit ?_
    measurable_id ENNReal.one_ne_top ?_ ?_ Metric.isBounded_closedBall fun _ => by simpa using tendsto_id
  · exact fun r => ⟨ENNReal.ofReal (2 * r), ENNReal.ofReal_ne_top, fun t => by simp⟩
  · intro y
    simp [Prod.fst_surjective.range_eq]
  · intro _ g
    rw [abs_of_nonneg (le_min zero_le_one (Real.exp_pos _).le)]
    exact min_le_left _ _

end Example

end Manin
