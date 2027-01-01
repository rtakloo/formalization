import Manin.AdelicData
import Manin.BumpFamily
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Compactification.OnePoint

/-! Lemma 13.3 to Proposition 15.1: the two Brauer groups.

The sum over rational orbits in case (H) is a sum over Br_U = Br(U)/Br(F), with evaluations on
U(𝔸) only. The comparison measure (4.4) uses Br_X = Br(X)/Br(F), with continuous evaluations on
X(𝔸). Here BU and BX are separate finite groups and `j : BX →+ BU` is restriction of classes.
Lemma 13.3, Corollary 14.6, the ramified half of Proposition 3.1 and β = #Br_X are hypotheses.
This file does not prove Proposition 15.1. -/

namespace Manin

open Filter MeasureTheory Set Topology Asymptotics

variable {A BU BX Y W M ι O : Type*} [Fintype BU] [AddCommGroup BU] [Fintype BX] [AddCommGroup BX]

/-- Evaluations of the classes of Br_U on U(𝔸) and of Br_X on X(𝔸), normalized to vanish at the
base point, with restriction `j` and the inclusion `ξ` of U(𝔸) in X(𝔸). No class of `BU` is
assumed to extend unless it is in the range of `j`. -/
structure HomBrauerBridge [TopologicalSpace A] [MeasurableSpace Y] (evU : BU → Y → ℂ)
    (evX : BX → A → ℂ) (ξ : Y → A) (j : BX →+ BU) : Prop where
  unit : ∀ y, evU 0 y = 1
  mul : ∀ b c y, evU (b + c) y = evU b y * evU c y
  measurable : ∀ b, Measurable (evU b)
  classes : BrauerEvaluations evX
  injective : Function.Injective j
  compat : ∀ c y, evU (j c) y = evX c (ξ y)

open Classical in
/-- The classes of Br_U which do not come from Br_X. -/
noncomputable def homNonextending (j : BX →+ BU) : Finset BU :=
  Finset.univ.filter fun b => b ∉ range j

/-- The integral of Proposition 3.1 with a phase `e` on the open orbit. -/
noncomputable def homWindow [MeasurableSpace Y] [Sub W] (ν : Measure Y) (ξ : Y → A) (u : Y → W)
    (e : Y → ℂ) (φ : A → ℂ) (g : W → ℝ) (t : W) : ℂ :=
  ∫ y, φ (ξ y) * e y * (g (u y - t) : ℂ) ∂ν

/-- The second case of Proposition 3.1: for each class outside Br_X and each fixed pair of tests,
the twisted integral tends to zero as all boundary coordinates tend to infinity. -/
def HomRamifiedLimit [TopologicalSpace A] [MeasurableSpace Y] [NormedAddCommGroup W] [Preorder W]
    (evU : BU → Y → ℂ) (j : BX →+ BU) (ν : Measure Y) (ξ : Y → A) (u : Y → W) : Prop :=
  ∀ b : BU, b ∉ range j → ∀ (φ : A → ℂ) (g : W → ℝ), Continuous φ → Continuous g →
    HasCompactSupport g → Tendsto (homWindow ν ξ u (evU b) φ g) atTop (𝓝 0)

/-! ### Finite sums -/

/-- A sum over Br_U is the sum over Br_X plus the sum over the other classes, with coefficient
one on each class. -/
theorem hom_brauer_sum_split [AddCommMonoid M] {j : BX →+ BU} (hj : Function.Injective j)
    (f : BU → M) : ∑ b, f b = ∑ c, f (j c) + ∑ b ∈ homNonextending j, f b := by
  classical
  have hr : Finset.univ.filter (fun b => b ∈ range j) = Finset.univ.image j := by
    ext b
    simp
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∈ range j), hr,
    Finset.sum_image fun _ _ _ _ h => hj h]
  congr 1

/-- The two group orders differ by the index of Br_X in Br_U. -/
theorem hom_brauer_card {j : BX →+ BU} (hj : Function.Injective j) :
    Fintype.card BU = Fintype.card BX * j.range.index := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← j.range.card_mul_index,
    Nat.card_congr (AddMonoidHom.ofInjective hj).toEquiv]

/-- Error version, without a limit. -/
theorem hom_brauer_norm_sub_le {j : BX →+ BU} (hj : Function.Injective j) (f : BU → ℂ) :
    ‖∑ b, f b - ∑ c, f (j c)‖ ≤ ∑ b ∈ homNonextending j, ‖f b‖ := by
  rw [hom_brauer_sum_split hj f, add_sub_cancel_left]
  exact norm_sum_le _ _

/-- If each nonextending term is negligible against the scale, so is the difference of the sums. -/
theorem hom_brauer_isLittleO {j : BX →+ BU} (hj : Function.Injective j) {l : Filter ι}
    {f : BU → ι → ℂ} {s : ι → ℝ} (hf : ∀ b, b ∉ range j → f b =o[l] s) :
    (fun i => ∑ b, f b i - ∑ c, f (j c) i) =o[l] s := by
  classical
  have h : (fun i => ∑ b, f b i - ∑ c, f (j c) i) =
      fun i => ∑ b ∈ homNonextending j, f b i := by
    funext i
    rw [hom_brauer_sum_split hj fun b => f b i, add_sub_cancel_left]
  rw [h]
  exact IsLittleO.sum fun b hb => hf b (by simpa [homNonextending] using hb)

/-- Conditional reduction on any filter: the normalized Br_U sum and the normalized Br_X sum have
the same limits. -/
theorem hom_brauer_limit_iff {j : BX →+ BU} (hj : Function.Injective j) {l : Filter ι}
    {f : BU → ι → ℂ} {s : ι → ℝ} (hf : ∀ b, b ∉ range j → f b =o[l] s) (L : ℂ) :
    Tendsto (fun i => (∑ b, f b i) / (s i : ℂ)) l (𝓝 L) ↔
      Tendsto (fun i => (∑ c, f (j c) i) / (s i : ℂ)) l (𝓝 L) := by
  have h : (fun i => ∑ b, f b i - ∑ c, f (j c) i) =o[l] fun i => (s i : ℂ) :=
    (hom_brauer_isLittleO hj hf).trans_isBigO
      (IsBigO.of_bound 1 (Eventually.of_forall fun i => by simp))
  have h0 := h.tendsto_div_nhds_zero
  constructor
  · intro hU
    simpa [sub_div] using hU.sub h0
  · intro hX
    simpa [sub_div] using hX.add h0

/-! ### Pointwise identities on the open orbit -/

section Pointwise

variable [TopologicalSpace A] [MeasurableSpace Y] {evU : BU → Y → ℂ} {evX : BX → A → ℂ}
    {ξ : Y → A} {j : BX →+ BU}

omit [Fintype BX] in
/-- Evaluations of a finite group have absolute value one. -/
theorem hom_brauer_norm (h : HomBrauerBridge evU evX ξ j) (b : BU) (y : Y) : ‖evU b y‖ = 1 := by
  let χ : AddChar BU ℂ := ⟨fun c => evU c y, h.unit y, fun c d => h.mul c d y⟩
  exact χ.norm_apply b

omit [Fintype BX] in
/-- Orthogonality for Br_U on U(𝔸). The value on the support is the order of Br_U. -/
theorem hom_brauer_eval_sum (h : HomBrauerBridge evU evX ξ j) (y : Y) :
    ∑ b, evU b y = (brauerSet evU).indicator (fun _ => (Fintype.card BU : ℂ)) y :=
  sum_brauer_eval h.unit h.mul y

omit [Fintype BX] in
/-- The normalized Br_U sum is the indicator of the Brauer set of U. -/
theorem hom_brauer_average (h : HomBrauerBridge evU evX ξ j) (y : Y) :
    (Fintype.card BU : ℂ)⁻¹ * ∑ b, evU b y = (brauerSet evU).indicator (fun _ => 1) y := by
  have hn : (Fintype.card BU : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hom_brauer_eval_sum h]
  by_cases hy : y ∈ brauerSet evU <;> simp [hy, hn]

omit [Fintype BU] [Fintype BX] in
/-- Orthogonality to Br_U implies orthogonality to Br_X. The converse is not claimed. -/
theorem hom_brauer_set_subset (h : HomBrauerBridge evU evX ξ j) :
    brauerSet evU ⊆ ξ ⁻¹' brauerSet evX :=
  fun y hy c => (h.compat c y).symm.trans (hy (j c))

/-- The Br_U sum is #Br_X on the preimage of the Brauer set of X, plus the other classes. -/
theorem hom_brauer_eval_split (h : HomBrauerBridge evU evX ξ j) (y : Y) :
    ∑ b, evU b y = (ξ ⁻¹' brauerSet evX).indicator (fun _ => (Fintype.card BX : ℂ)) y +
      ∑ b ∈ homNonextending j, evU b y := by
  rw [hom_brauer_sum_split h.injective fun b => evU b y]
  simp only [h.compat]
  rw [sum_brauer_eval h.classes.zero h.classes.add]
  rfl

omit [Fintype BX] in
/-- The Brauer set of U is measurable. -/
theorem hom_brauer_measurableSet (h : HomBrauerBridge evU evX ξ j) :
    MeasurableSet (brauerSet evU) := by
  unfold brauerSet
  rw [setOf_forall]
  exact MeasurableSet.iInter fun b => h.measurable b (measurableSet_singleton 1)

omit [Fintype BX] in
/-- Integrate the orbit identity of Lemma 13.3, supplied as `horb`, against an integrable
function. The Tamagawa numbers stay with the orbits, and each class has coefficient one. -/
theorem hom_brauer_orbit_sum [Countable O] (h : HomBrauerBridge evU evX ξ j) {ν : Measure Y}
    {τ : O → ℝ} {Ω : O → Set Y} (hτ : ∀ z, 0 ≤ τ z) (hΩ : ∀ z, MeasurableSet (Ω z))
    (horb : ∀ y, HasSum (fun z => (Ω z).indicator (fun _ => (τ z : ℂ)) y) (∑ b, evU b y))
    {f : Y → ℂ} (hf : Integrable f ν) :
    HasSum (fun z => (τ z : ℂ) * ∫ y in Ω z, f y ∂ν) (∑ b, ∫ y, f y * evU b y ∂ν) := by
  let w : O → Y → ℝ := fun z => (Ω z).indicator fun _ => τ z
  have hwc (z : O) (y : Y) : (Ω z).indicator (fun _ => (τ z : ℂ)) y = (w z y : ℂ) := by
    by_cases hy : y ∈ Ω z <;> simp [w, hy]
  have hw (y : Y) : HasSum (fun z => w z y)
      ((brauerSet evU).indicator (fun _ => (Fintype.card BU : ℝ)) y) := by
    have hs := horb y
    simp only [hwc, hom_brauer_eval_sum h] at hs
    have hr := Complex.hasSum_re hs
    by_cases hy : y ∈ brauerSet evU <;> simpa [hy] using hr
  have hw0 (z : O) (y : Y) : 0 ≤ w z y := indicator_nonneg (fun _ _ => hτ z) y
  have hi (b : BU) : Integrable (fun y => f y * evU b y) ν :=
    hf.norm.mono' (hf.1.mul (h.measurable b).aestronglyMeasurable)
      (Eventually.of_forall fun y => by rw [norm_mul, hom_brauer_norm h, mul_one])
  have hterm (z : O) : (τ z : ℂ) * ∫ y in Ω z, f y ∂ν = ∫ y, f y * (w z y : ℂ) ∂ν := by
    rw [← integral_indicator (hΩ z), ← integral_const_mul]
    congr 1
    funext y
    by_cases hy : y ∈ Ω z <;> simp [w, hy, mul_comm]
  simp only [hterm]
  rw [← integral_finset_sum _ fun b _ => hi b]
  refine hasSum_integral_of_dominated_convergence (fun z y => ‖f y‖ * w z y) ?_ ?_ ?_ ?_ ?_
  · intro z
    exact hf.1.mul (Complex.measurable_ofReal.comp
      (measurable_const.indicator (hΩ z))).aestronglyMeasurable
  · intro z
    refine Eventually.of_forall fun y => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 z y)]
  · exact Eventually.of_forall fun y => (hw y).summable.mul_left _
  · have ht : (fun y => ∑' z, ‖f y‖ * w z y) =
        (brauerSet evU).indicator fun y => ‖f y‖ * (Fintype.card BU : ℝ) := by
      funext y
      rw [((hw y).mul_left _).tsum_eq]
      by_cases hy : y ∈ brauerSet evU <;> simp [hy]
    rw [ht]
    exact (hf.norm.mul_const _).indicator (hom_brauer_measurableSet h)
  · refine Eventually.of_forall fun y => ?_
    have hs := (horb y).mul_left (f y)
    simpa only [hwc, Finset.mul_sum] using hs

end Pointwise

/-! ### Integrals over translated windows -/

section Window

variable [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
    [MeasurableSpace Y] [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]
    {evU : BU → Y → ℂ} {evX : BX → A → ℂ} {ξ : Y → A} {j : BX →+ BU}
    {ν : Measure Y} {u : Y → W} {φ : A → ℂ} {g : W → ℝ}

omit [Fintype BX] in
/-- All classes, extending or not, give integrable functions on translated windows. -/
theorem hom_brauer_integrable (h : HomBrauerBridge evU evX ξ j) (hb : VolumeBoxBound ν u)
    (hξ : Measurable ξ) (hu : Measurable u) (hφ : Continuous φ) (hg : Continuous g)
    (hc : HasCompactSupport g) (b : BU) (t : W) :
    Integrable (fun y => φ (ξ y) * evU b y * (g (u y - t) : ℂ)) ν := by
  have hi := integrable_box_test hb hξ hu hφ hg hc t
  have he : (fun y => φ (ξ y) * evU b y * (g (u y - t) : ℂ)) =
      fun y => φ (ξ y) * (g (u y - t) : ℂ) * evU b y := by
    funext y
    exact mul_right_comm _ _ _
  rw [he]
  exact hi.norm.mono' (hi.1.mul (h.measurable b).aestronglyMeasurable)
    (Eventually.of_forall fun y => by rw [norm_mul, hom_brauer_norm h, mul_one])

omit [Fintype BX] [MeasurableSpace A] [OpensMeasurableSpace A] in
/-- One bound for all classes and all centers, as used for (15.1). -/
theorem hom_brauer_bounded (h : HomBrauerBridge evU evX ξ j) (hb : VolumeBoxBound ν u)
    (hu : Measurable u) (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : BU) (t : W), ‖homWindow ν ξ u (evU b) φ g t‖ ≤ K := by
  obtain ⟨K, hK, hm⟩ := box_test_majorant (ξ := ξ) hb hu hφ hg hc
  refine ⟨K, hK, fun b t => ?_⟩
  obtain ⟨f, hi, hf, hle⟩ := hm t
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun y => ?_)).trans hf
  rw [mul_right_comm, norm_mul, hom_brauer_norm h, mul_one]
  exact hle y

omit [CompactSpace A] [Fintype BU] [Fintype BX] in
/-- An extending term is the integral of the continuous class on X(𝔸), against the image of ν in
X(𝔸) × W. -/
theorem hom_brauer_push (h : HomBrauerBridge evU evX ξ j) (hξ : Measurable ξ) (hu : Measurable u)
    (hφ : Continuous φ) (hg : Continuous g) (c : BX) (t : W) :
    homWindow ν ξ u (evU (j c)) φ g t =
      ∫ p, φ p.1 * evX c p.1 * (g (p.2 - t) : ℂ) ∂ν.map fun y => (ξ y, u y) := by
  have ht : Measurable fun w : W => (g (w - t) : ℂ) :=
    (Complex.continuous_ofReal.comp (hg.comp (continuous_id.sub continuous_const))).measurable
  have hm : Measurable fun p : A × W => φ p.1 * evX c p.1 * (g (p.2 - t) : ℂ) :=
    ((hφ.mul (h.classes.continuous c)).measurable.comp measurable_fst).mul
      (ht.comp measurable_snd)
  rw [integral_map (hξ.prodMk hu).aemeasurable hm.aestronglyMeasurable]
  simp only [homWindow, h.compat]

omit [Fintype BU] in
/-- The extending classes together give #Br_X times the integral over the Brauer condition of X. -/
theorem hom_brauer_extending_sum (h : HomBrauerBridge evU evX ξ j) (hb : VolumeBoxBound ν u)
    (hξ : Measurable ξ) (hu : Measurable u) (hφ : Continuous φ) (hg : Continuous g)
    (hc : HasCompactSupport g) (t : W) :
    ∑ c, homWindow ν ξ u (evU (j c)) φ g t = (Fintype.card BX : ℂ) *
      ∫ y in ξ ⁻¹' brauerSet evX, φ (ξ y) * (g (u y - t) : ℂ) ∂ν := by
  simp only [homWindow, h.compat]
  exact sum_integral_brauer_box h.classes hb hξ hu hφ hg hc t

/-- Exact splitting of the integrated Br_U sum. -/
theorem hom_brauer_window_split (h : HomBrauerBridge evU evX ξ j) (hb : VolumeBoxBound ν u)
    (hξ : Measurable ξ) (hu : Measurable u) (hφ : Continuous φ) (hg : Continuous g)
    (hc : HasCompactSupport g) (t : W) :
    ∑ b, homWindow ν ξ u (evU b) φ g t = (Fintype.card BX : ℂ) *
        (∫ y in ξ ⁻¹' brauerSet evX, φ (ξ y) * (g (u y - t) : ℂ) ∂ν) +
      ∑ b ∈ homNonextending j, homWindow ν ξ u (evU b) φ g t := by
  rw [hom_brauer_sum_split h.injective, hom_brauer_extending_sum h hb hξ hu hφ hg hc]

/-- Error version for the integrals, at each center and without a limit. -/
theorem hom_brauer_window_error (h : HomBrauerBridge evU evX ξ j) (hb : VolumeBoxBound ν u)
    (hξ : Measurable ξ) (hu : Measurable u) (hφ : Continuous φ) (hg : Continuous g)
    (hc : HasCompactSupport g) (t : W) :
    ‖∑ b, homWindow ν ξ u (evU b) φ g t - (Fintype.card BX : ℂ) *
        ∫ y in ξ ⁻¹' brauerSet evX, φ (ξ y) * (g (u y - t) : ℂ) ∂ν‖ ≤
      ∑ b ∈ homNonextending j, ‖homWindow ν ξ u (evU b) φ g t‖ := by
  rw [hom_brauer_window_split h hb hξ hu hφ hg hc, add_sub_cancel_left]
  exact norm_sum_le _ _

variable [Preorder W]

/-- With the ramified half of Proposition 3.1, the Br_U sum reduces to the Br_X main term. -/
theorem hom_brauer_window_reduction (h : HomBrauerBridge evU evX ξ j) (hb : VolumeBoxBound ν u)
    (hξ : Measurable ξ) (hu : Measurable u) (hr : HomRamifiedLimit evU j ν ξ u)
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun t => ∑ b, homWindow ν ξ u (evU b) φ g t - (Fintype.card BX : ℂ) *
      ∫ y in ξ ⁻¹' brauerSet evX, φ (ξ y) * (g (u y - t) : ℂ) ∂ν) atTop (𝓝 0) := by
  simp only [hom_brauer_window_split h hb hξ hu hφ hg hc, add_sub_cancel_left]
  rw [← Finset.sum_const_zero (s := homNonextending j)]
  exact tendsto_finset_sum _ fun b hb => hr b (by simpa [homNonextending] using hb) φ g hφ hg hc

/-- With both halves of Proposition 3.1, the Br_U sum has the limit given by Br_X alone. -/
theorem hom_brauer_window_limit {ω : Measure A} {dw : Measure W}
    (h : HomBrauerBridge evU evX ξ j) (hb : VolumeBoxBound ν u)
    (hξ : Measurable ξ) (hu : Measurable u) (hr : HomRamifiedLimit evU j ν ξ u)
    (hv : UntwistedLimit ν ξ u ω dw)
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun t => ∑ b, homWindow ν ξ u (evU b) φ g t) atTop
      (𝓝 ((Fintype.card BX : ℂ) *
        ((∫ a in brauerSet evX, φ a ∂ω) * ((∫ w, g w ∂dw : ℝ) : ℂ)))) := by
  have hs := isClopen_brauerSet h.classes.zero h.classes.add h.classes.continuous
  have hl := (untwistedLimit_restrict hv hξ hs φ g hφ hg hc).const_mul (Fintype.card BX : ℂ)
  simpa using (hom_brauer_window_reduction h hb hξ hu hr hφ hg hc).add hl

end Window

/-! ### The comparison mean (4.4) and the estimate (4.7) -/

section Adelic

variable {P E Z K : Type*} [MeasurableSpace A] [TopologicalSpace A] [CompactSpace A]
    [OpensMeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [MeasurableSpace Y] [MeasurableSpace Z]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [BorelSpace Z] {r : ℕ}
    {D : CountingData P A (E →L[ℝ] ℝ)} {C : Set E} {dt : Measure (E →L[ℝ] ℝ)}
    {ω : Measure A} {evU : BU → Y → ℂ} {evX : BX → A → ℂ} {j : BX →+ BU}
    (H : AdelicData D C dt ω evX Y Z r) {φ : A → ℂ} {g : (E →L[ℝ] ℝ) → ℝ}

/-- The term of a class in the display after (15.1): the character coordinates of the
height test are integrated out and the boundary coordinates of `t` are used. -/
noncomputable def homAdelicTerm (e : Y → ℂ) (φ : A → ℂ) (g : (E →L[ℝ] ℝ) → ℝ)
    (t : E →L[ℝ] ℝ) : ℂ :=
  homWindow H.ν H.ξ H.u e φ (heightMarginal H.chart H.da g) (H.chart t).1

omit [Fintype BU] in
/-- The Br_X part is the comparison mean times the lattice index. The equality β = #Br_X enters
through the field `card` of the adelic data. -/
theorem hom_brauer_comparisonMean (h : HomBrauerBridge evU evX H.ξ j) (hφ : Continuous φ)
    (hg : Continuous g) (hc : HasCompactSupport g) (t : E →L[ℝ] ℝ) :
    ∑ c, homAdelicTerm H (evU (j c)) φ g t = (H.index : ℂ) * comparisonMean H φ g t := by
  letI := H.haar_da
  have hi : (H.index : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr H.index_pos.ne'
  simp only [homAdelicTerm]
  rw [hom_brauer_extending_sum h H.bounded H.measurable_ξ H.measurable_u hφ
    (continuous_heightMarginal H.chart H.da hg hc) (compact_heightMarginal H.chart H.da hc),
    comparisonMean, adelicMean, H.card, ← mul_assoc, mul_div_cancel₀ _ hi, Complex.ofReal_natCast]

/-- The Br_U sum differs from the comparison mean exactly by the nonextending classes. -/
theorem hom_brauer_adelic_split (h : HomBrauerBridge evU evX H.ξ j) (hφ : Continuous φ)
    (hg : Continuous g) (hc : HasCompactSupport g) (t : E →L[ℝ] ℝ) :
    ∑ b, homAdelicTerm H (evU b) φ g t = (H.index : ℂ) * comparisonMean H φ g t +
      ∑ b ∈ homNonextending j, homAdelicTerm H (evU b) φ g t := by
  rw [hom_brauer_sum_split h.injective, hom_brauer_comparisonMean H h hφ hg hc]

/-- The reduction as ⟨L,t⟩ tends to infinity for every nonzero effective L. -/
theorem hom_brauer_adelic_reduction (h : HomBrauerBridge evU evX H.ξ j)
    (hr : HomRamifiedLimit evU j H.ν H.ξ H.u) (hφ : Continuous φ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun t => ∑ b, homAdelicTerm H (evU b) φ g t -
      (H.index : ℂ) * comparisonMean H φ g t) (deepFilter C) (𝓝 0) := by
  letI := H.haar_da
  simp only [hom_brauer_adelic_split H h hφ hg hc, add_sub_cancel_left]
  rw [← Finset.sum_const_zero (s := homNonextending j)]
  refine tendsto_finset_sum _ fun b hb => ?_
  exact (hr b (by simpa [homNonextending] using hb) φ _ hφ
    (continuous_heightMarginal H.chart H.da hg hc)
    (compact_heightMarginal H.chart H.da hc)).comp
      (tendsto_boundary_atTop H.chart H.coordinate H.effective)

/-- The sum over rational orbits in (15.1) after the periods are replaced by one: the Tamagawa
number times the integral over the adelic orbit, summed over the orbits. -/
noncomputable def homOrbitSum (τ : O → ℝ) (Ω : O → Set Y) (φ : A → ℂ) (g : (E →L[ℝ] ℝ) → ℝ)
    (t : E →L[ℝ] ℝ) : ℂ :=
  ∑' z, (τ z : ℂ) * ∫ y in Ω z,
    φ (H.ξ y) * (heightMarginal H.chart H.da g (H.u y - (H.chart t).1) : ℂ) ∂H.ν

/-- Lemma 13.3, supplied as `horb`, turns the orbit sum into the Br_U sum with coefficient one. -/
theorem hom_brauer_orbit_terms [Countable O] (h : HomBrauerBridge evU evX H.ξ j)
    {τ : O → ℝ} {Ω : O → Set Y} (hτ : ∀ z, 0 ≤ τ z) (hΩ : ∀ z, MeasurableSet (Ω z))
    (horb : ∀ y, HasSum (fun z => (Ω z).indicator (fun _ => (τ z : ℂ)) y) (∑ b, evU b y))
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) (t : E →L[ℝ] ℝ) :
    homOrbitSum H τ Ω φ g t = ∑ b, homAdelicTerm H (evU b) φ g t := by
  letI := H.haar_da
  have hi := integrable_box_test H.bounded H.measurable_ξ H.measurable_u hφ
    (continuous_heightMarginal H.chart H.da hg hc)
    (compact_heightMarginal H.chart H.da hc) (H.chart t).1
  rw [homOrbitSum, (hom_brauer_orbit_sum h hτ hΩ horb hi).tsum_eq]
  refine Finset.sum_congr rfl fun b _ => integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact mul_right_comm _ _ _

/-- The last steps of the proof of Proposition 15.1, as an implication. Inputs: the orbit identity
of Lemma 13.3 (`horb`), the ramified half of Proposition 3.1 (`hr`), index one (`hi`), and for each
bump the replacement of the periods in (15.1) by one (`hp`). The conclusion is (4.7). -/
theorem hom_brauer_bumpError [Countable O] [TopologicalSpace K] [Monoid K] [MeasurableSpace K]
    {κ : (E →L[ℝ] ℝ) →L[ℝ] ℝ} (F : SmoothingFamily D κ K)
    (h : HomBrauerBridge evU evX H.ξ j) (hi : H.index = 1)
    (hr : HomRamifiedLimit evU j H.ν H.ξ H.u)
    {τ : O → ℝ} {Ω : O → Set Y} (hτ : ∀ z, 0 ≤ τ z) (hΩ : ∀ z, MeasurableSet (Ω z))
    (horb : ∀ y, HasSum (fun z => (Ω z).indicator (fun _ => (τ z : ℂ)) y) (∑ b, evU b y))
    (hp : BumpError F (deepFilter C) id (homOrbitSum H τ Ω)) :
    BumpError F (deepFilter C) id (comparisonMean H) := by
  intro μ hμ φ g hφ hg hc
  have h1 := hp μ hμ φ g hφ hg hc
  have h2 := hom_brauer_adelic_reduction H h hr hφ hg hc
  simp only [hi, Complex.ofReal_one, one_mul] at h2
  simp only [id, hom_brauer_orbit_terms H h hτ hΩ horb hφ hg hc] at h1 ⊢
  simpa using h1.add h2

end Adelic

/-! ### An example with a class that does not extend

The open orbit is ℝ × Bool, two lines, and the compactification adds one point. The group of U has
order two and its nontrivial class is the sign of the line. The group of X is trivial. -/

section Example

/-- The nontrivial class is −1 on the second line. -/
noncomputable def homSign (b : ZMod 2) (y : ℝ × Bool) : ℂ := if b = 1 ∧ y.2 = true then -1 else 1

/-- Half of Lebesgue measure on each line. -/
noncomputable def homLines : Measure (ℝ × Bool) :=
  (2⁻¹ : ENNReal) • (volume.map (fun x : ℝ => (x, false)) + volume.map fun x : ℝ => (x, true))

/-- Borel sets on the compactified pair of lines. -/
noncomputable local instance homExampleMeasurable : MeasurableSpace (OnePoint (ℝ × Bool)) := borel _

private noncomputable instance homExampleBorel : BorelSpace (OnePoint (ℝ × Bool)) := ⟨rfl⟩

/-- All conditions on the two families hold in the example. -/
theorem hom_brauer_example_bridge : HomBrauerBridge homSign
    (fun (_ : Unit) (_ : OnePoint (ℝ × Bool)) => (1 : ℂ)) (fun y => (y : OnePoint (ℝ × Bool)))
    (0 : Unit →+ ZMod 2) where
  unit y := by simp [homSign]
  mul b c y := by
    obtain ⟨x, s⟩ := y
    fin_cases b <;> fin_cases c <;> cases s <;> simp [homSign]
  measurable b := by
    have hs : MeasurableSet {y : ℝ × Bool | b = 1 ∧ y.2 = true} :=
      (MeasurableSet.const _).inter (measurable_snd (measurableSet_singleton true))
    exact Measurable.ite hs measurable_const measurable_const
  classes := ⟨fun _ => rfl, fun _ _ _ => (one_mul 1).symm, fun _ => continuous_const⟩
  injective _ _ _ := rfl
  compat c y := by simp [homSign]

/-- The nontrivial class is outside the range of restriction. -/
theorem hom_brauer_example_strict : (1 : ZMod 2) ∉ range (0 : Unit →+ ZMod 2) := by
  rintro ⟨_, h⟩
  exact zero_ne_one h

/-- Far out on either line one approaches the added point. -/
theorem hom_brauer_example_escape (x : ℝ) (s : Bool) :
    Tendsto (fun t : ℝ => ((x + t, s) : ℝ × Bool)) atTop (coclosedCompact (ℝ × Bool)) := by
  rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  obtain ⟨B, hB⟩ := (hK.image continuous_fst).bddAbove
  filter_upwards [eventually_gt_atTop (B - x)] with t ht hm
  have h : x + t ≤ B := hB ⟨_, hm, rfl⟩
  linarith

/-- The nontrivial evaluation is not the restriction of any continuous function on the
compactification. -/
theorem hom_brauer_example_discontinuous :
    ¬ ∃ f : OnePoint (ℝ × Bool) → ℂ, Continuous f ∧ ∀ y : ℝ × Bool, f y = homSign 1 y := by
  rintro ⟨f, hf, he⟩
  have hl (s : Bool) :
      Tendsto (fun t : ℝ => homSign 1 (0 + t, s)) atTop (𝓝 (f OnePoint.infty)) := by
    have h := (OnePoint.continuousAt_infty'.mp hf.continuousAt).comp
      (hom_brauer_example_escape 0 s)
    simpa only [Function.comp_def, he] using h
  have h0 : Tendsto (fun _ : ℝ => (1 : ℂ)) atTop (𝓝 (f OnePoint.infty)) := by
    simpa [homSign] using hl false
  have h1 : Tendsto (fun _ : ℝ => (-1 : ℂ)) atTop (𝓝 (f OnePoint.infty)) := by
    simpa [homSign] using hl true
  have h2 := (tendsto_nhds_unique h0 tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique h1 tendsto_const_nhds)
  norm_num at h2

/-- The windows have uniformly bounded mass. -/
theorem hom_brauer_example_box : VolumeBoxBound homLines (Prod.fst : ℝ × Bool → ℝ) := by
  intro r
  refine ⟨2⁻¹ * (ENNReal.ofReal (2 * r) + ENNReal.ofReal (2 * r)), ?_, fun t => le_of_eq ?_⟩
  · exact ENNReal.mul_ne_top (by simp) (by simp)
  have hm : MeasurableSet ((Prod.fst : ℝ × Bool → ℝ) ⁻¹' Metric.closedBall t r) :=
    measurable_fst measurableSet_closedBall
  have hp (s : Bool) : (fun x : ℝ => (x, s)) ⁻¹' (Prod.fst ⁻¹' Metric.closedBall t r) =
      Metric.closedBall t r := rfl
  rw [homLines, Measure.smul_apply, Measure.add_apply, Measure.map_apply (by fun_prop) hm,
    Measure.map_apply (by fun_prop) hm, hp, hp, Real.volume_closedBall, smul_eq_mul]

/-- Integrals in the example are averages over the two lines. -/
theorem hom_brauer_example_integral {f : ℝ × Bool → ℂ} (hf : Measurable f)
    (hi : ∀ s, Integrable fun x : ℝ => f (x, s)) :
    ∫ y, f y ∂homLines = 2⁻¹ * ((∫ x : ℝ, f (x, false)) + ∫ x : ℝ, f (x, true)) := by
  have hs (s : Bool) : Measurable fun x : ℝ => (x, s) := by fun_prop
  have hm (s : Bool) : Integrable f (volume.map fun x : ℝ => (x, s)) :=
    (integrable_map_measure hf.aestronglyMeasurable (hs s).aemeasurable).mpr (hi s)
  rw [homLines, integral_smul_measure, integral_add_measure (hm false) (hm true),
    integral_map (hs false).aemeasurable hf.aestronglyMeasurable,
    integral_map (hs true).aemeasurable hf.aestronglyMeasurable]
  simp [mul_add]

/-- On each line a continuous test tends to its value at the added point. -/
theorem hom_brauer_example_line {φ : OnePoint (ℝ × Bool) → ℂ} {g : ℝ → ℝ} (hφ : Continuous φ)
    (hg : Continuous g) (hc : HasCompactSupport g) (s : Bool) :
    Tendsto (fun t : ℝ => ∫ x : ℝ, φ ((x, s) : ℝ × Bool) * (g (x - t) : ℂ)) atTop
      (𝓝 (φ OnePoint.infty * ((∫ x, g x : ℝ) : ℂ))) := by
  have hmove (t : ℝ) : ∫ x : ℝ, φ ((x, s) : ℝ × Bool) * (g (x - t) : ℂ) =
      ∫ x : ℝ, φ ((x + t, s) : ℝ × Bool) * (g x : ℂ) := by
    rw [← integral_add_right_eq_self (fun x : ℝ => φ ((x, s) : ℝ × Bool) * (g (x - t) : ℂ)) t]
    simp only [add_sub_cancel_right]
  simp only [hmove]
  rw [← integral_complex_ofReal, ← integral_const_mul]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hc
  refine tendsto_integral_filter_of_dominated_convergence (fun x => M * ‖g x‖) ?_ ?_
    (hgi.norm.const_mul M) ?_
  · refine Eventually.of_forall fun t => Continuous.aestronglyMeasurable ?_
    exact (hφ.comp (OnePoint.continuous_coe.comp (by fun_prop))).mul
      (Complex.continuous_ofReal.comp hg)
  · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hM _ (mem_univ _)) (norm_nonneg _)
  · refine Eventually.of_forall fun x => Tendsto.mul_const _ ?_
    exact (OnePoint.continuousAt_infty'.mp hφ.continuousAt).comp (hom_brauer_example_escape x s)

/-- The window of a class is the average over the lines with the sign on the second. -/
theorem hom_brauer_example_window (b : ZMod 2) {φ : OnePoint (ℝ × Bool) → ℂ} {g : ℝ → ℝ}
    (hφ : Continuous φ) (hg : Continuous g) (hc : HasCompactSupport g) (t : ℝ) :
    homWindow homLines (fun y => (y : OnePoint (ℝ × Bool))) Prod.fst (homSign b) φ g t =
      2⁻¹ * ((∫ x : ℝ, φ ((x, false) : ℝ × Bool) * (g (x - t) : ℂ)) +
        homSign b (0, true) * ∫ x : ℝ, φ ((x, true) : ℝ × Bool) * (g (x - t) : ℂ)) := by
  have hl (s : Bool) : Integrable fun x : ℝ => φ ((x, s) : ℝ × Bool) * (g (x - t) : ℂ) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (hφ.comp (OnePoint.continuous_coe.comp (by fun_prop))).mul
        (Complex.continuous_ofReal.comp (hg.comp (by fun_prop)))
    · have h1 : HasCompactSupport fun x : ℝ => g (x - t) :=
        hc.comp_homeomorph (Homeomorph.subRight t)
      exact (h1.comp_left (g := fun z : ℝ => (z : ℂ)) Complex.ofReal_zero).mul_left
  have hs (x : ℝ) (s : Bool) : homSign b (x, s) = homSign b (0, s) := rfl
  have hf : homSign b (0, false) = 1 := by simp [homSign]
  have hm : Measurable fun y : ℝ × Bool => φ y * homSign b y * (g (y.1 - t) : ℂ) :=
    ((hφ.comp OnePoint.continuous_coe).measurable.mul
      (hom_brauer_example_bridge.measurable b)).mul
        (Complex.measurable_ofReal.comp (hg.measurable.comp (measurable_fst.sub_const t)))
  have he (x : ℝ) (s : Bool) : φ ((x, s) : ℝ × Bool) * homSign b (x, s) * (g (x - t) : ℂ) =
      homSign b (0, s) * (φ ((x, s) : ℝ × Bool) * (g (x - t) : ℂ)) := by
    rw [hs]
    ring
  rw [homWindow, hom_brauer_example_integral hm fun s => by
    simp only [he]
    exact (hl s).const_mul _]
  simp only [he, integral_const_mul, hf, one_mul]

/-- The first half of Proposition 3.1 in the example, with limit measure at the added point. -/
theorem hom_brauer_example_untwisted :
    UntwistedLimit homLines (fun y => (y : OnePoint (ℝ × Bool))) Prod.fst
      (Measure.dirac OnePoint.infty) volume := by
  intro φ g hφ hg hc
  have h := ((hom_brauer_example_line hφ hg hc false).add
    (hom_brauer_example_line hφ hg hc true)).const_mul (2⁻¹ : ℂ)
  have h1 (y : ℝ × Bool) : homSign 0 y = 1 := by simp [homSign]
  have hw := hom_brauer_example_window 0 hφ hg hc
  simp only [homWindow, h1, mul_one, one_mul] at hw
  simp only [hw, integral_dirac]
  convert h using 2
  ring

/-- The second half of Proposition 3.1 in the example. The two lines cancel in the limit. -/
theorem hom_brauer_example_ramified :
    HomRamifiedLimit homSign (0 : Unit →+ ZMod 2) homLines
      (fun y => (y : OnePoint (ℝ × Bool))) Prod.fst := by
  intro b hb φ g hφ hg hc
  have hb1 : b = 1 := by
    fin_cases b
    · exact absurd ⟨(), rfl⟩ hb
    · rfl
  have hs : homSign b (0, true) = -1 := by simp [homSign, hb1]
  have h := ((hom_brauer_example_line hφ hg hc false).add
    ((hom_brauer_example_line hφ hg hc true).const_mul (-1))).const_mul (2⁻¹ : ℂ)
  rw [show homWindow homLines (fun y => (y : OnePoint (ℝ × Bool))) Prod.fst (homSign b) φ g = _
    from funext (hom_brauer_example_window b hφ hg hc), hs]
  convert h using 2
  ring

/-- The hypotheses of `hom_brauer_window_limit` hold together in the example. The sum over the two
classes of U has the limit given by the one class of X. -/
theorem hom_brauer_example_limit {φ : OnePoint (ℝ × Bool) → ℂ} {g : ℝ → ℝ} (hφ : Continuous φ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun t => ∑ b, homWindow homLines (fun y => (y : OnePoint (ℝ × Bool))) Prod.fst
      (homSign b) φ g t) atTop (𝓝 (φ OnePoint.infty * ((∫ x, g x : ℝ) : ℂ))) := by
  have h := hom_brauer_window_limit hom_brauer_example_bridge hom_brauer_example_box
    OnePoint.continuous_coe.measurable measurable_fst hom_brauer_example_ramified
    hom_brauer_example_untwisted hφ hg hc
  simpa [brauerSet] using h

end Example

end Manin
