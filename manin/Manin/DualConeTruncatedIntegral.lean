import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.Analysis.Convex.Caratheodory

/-!
# The full truncated dual cone integral in §16

Use a finite simplicial cover in normalized ray coordinates. Replace
one coordinate by total height. Integrate the product majorant on all
of coordinate space and sum over charts, allowing overlaps.
-/

namespace Manin.TruncatedCone
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Finset
open scoped NNReal
variable {n : ℕ}

def replace (j : Fin n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := if i = j then ∑ k, x k else x i
  map_add' x y := by ext i; by_cases h : i = j <;> simp [h, Finset.sum_add_distrib]
  map_smul' r x := by ext i; by_cases h : i = j <;> simp [h, Finset.mul_sum]

theorem replace_injective (j : Fin n) : Function.Injective (replace j) := by
  intro x y h
  have he (i : Fin n) (hi : i ≠ j) : x i = y i := by
    simpa [replace, hi] using congrFun h i
  have hs : ∑ i, x i = ∑ i, y i := by simpa [replace] using congrFun h j
  have hu : ∑ i ∈ univ.erase j, x i = ∑ i ∈ univ.erase j, y i :=
    sum_congr rfl (fun i hi => he i (mem_erase.mp hi).1)
  funext i
  by_cases e : i = j
  · subst i
    rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ y (mem_univ j), hu] at hs
    exact add_left_cancel hs
  exact he i e

def shear (j : Fin n) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (LinearEquiv.ofBijective (replace j) ⟨replace_injective j,
    LinearMap.injective_iff_surjective.mp (replace_injective j)⟩).toContinuousLinearEquiv

def factor (a R : ℝ) (d : Fin n → ℝ) (j i : Fin n) : ℝ → ℝ :=
  if i = j then (Set.Iic R).indicator (fun t => Real.exp (a * t))
  else if d i = a then (Set.Icc 0 (1 + R)).indicator (fun _ => (1 : ℝ))
  else (Set.Ici 0).indicator (fun t => Real.exp ((d i - a) * t))

theorem factor_nonneg (a R : ℝ) (d : Fin n → ℝ) (j i : Fin n) (t : ℝ) :
    0 ≤ factor a R d j i t := by
  unfold factor
  split_ifs <;> apply Set.indicator_nonneg <;> intros <;> positivity

variable {a R : ℝ} {d : Fin n → ℝ}

theorem factor_integrable (ha : 0 < a) (hd : ∀ i, d i ≤ a) (j i : Fin n) :
    Integrable (factor a R d j i) := by
  unfold factor
  split_ifs with h h'
  · exact (integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_exp_mul_Iic ha R)
  · exact (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const.mpr (Or.inr measure_Icc_lt_top))
  · exact (integrable_indicator_iff measurableSet_Ici).mpr
      (integrableOn_Ici_iff_integrableOn_Ioi.mpr
        (integrableOn_exp_mul_Ioi (sub_neg.mpr (lt_of_le_of_ne (hd i) h')) 0))

def weight (a : ℝ) (d : Fin n → ℝ) (j : Fin n) : ℝ :=
  (∏ i ∈ univ.erase j, if d i = a then (1 : ℝ) else -1 / (d i - a)) / a

def free (a : ℝ) (d : Fin n → ℝ) (j : Fin n) :=
  ((univ.erase j).filter fun i => d i = a).card

def density (a R : ℝ) (d : Fin n → ℝ) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  ∏ i, factor a R d j i (x i)

theorem density_integral (ha : 0 < a) (hR : 0 ≤ R) (hd : ∀ i, d i ≤ a) (j : Fin n) :
    (∫ x, density a R d j x) =
      weight a d j * (Real.exp (a * R) * (1 + R) ^ free a d j) := by
  unfold density
  rw [integral_fintype_prod_eq_prod (E := fun _ => ℝ) _ (factor a R d j),
    ← Finset.prod_erase_mul _ _ (mem_univ j)]
  have hj : (∫ x, factor a R d j j x) = Real.exp (a * R) / a := by
    rw [factor, if_pos rfl, integral_indicator measurableSet_Iic, integral_exp_mul_Iic ha]
  have hi (i : Fin n) (h : i ∈ univ.erase j) :
      (∫ x, factor a R d j i x) =
        (if d i = a then (1 : ℝ) else -1 / (d i - a)) * (if d i = a then 1 + R else 1) := by
    rw [factor, if_neg (mem_erase.mp h).1]
    split_ifs with e
    · rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
        (show (0 : ℝ) ≤ 1 + R by linarith)]
      simp
    · rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
        integral_exp_mul_Ioi (sub_neg.mpr (lt_of_le_of_ne (hd i) e))]
      simp
  rw [hj, Finset.prod_congr rfl hi, prod_mul_distrib]
  have hh : (∏ i ∈ univ.erase j, if d i = a then 1 + R else 1) = (1 + R) ^ free a d j := by
    rw [Finset.prod_ite, prod_const, prod_const_one, mul_one]
    rfl
  rw [hh]
  unfold weight free
  ring


theorem density_nonneg (a R : ℝ) (d : Fin n → ℝ) (j : Fin n) (x : Fin n → ℝ) :
    0 ≤ density a R d j x :=
  Finset.prod_nonneg (fun i _ => factor_nonneg a R d j i (x i))

theorem dominates (hd : ∀ i, d i ≤ a) (j : Fin n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hr : ∑ i, x i ≤ R) :
    Real.exp (∑ i, d i * x i) ≤ density a R d j (shear j x) := by
  have hj : factor a R d j j (shear j x j) = Real.exp (a * ∑ i, x i) := by
    have he : shear j x j = ∑ i, x i := if_pos rfl
    rw [factor, if_pos rfl, he, Set.indicator_of_mem (show ∑ i, x i ∈ Set.Iic R from hr)]
  have hi (i : Fin n) (h : i ∈ univ.erase j) :
      factor a R d j i (shear j x i) = Real.exp ((d i - a) * x i) := by
    have hn := (mem_erase.mp h).1
    have he : shear j x i = x i := if_neg hn
    rw [factor, if_neg hn, he]
    split_ifs with e
    · have hl := (Finset.single_le_sum (f := x) (fun k _ => hx k) (mem_univ i)).trans hr
      rw [Set.indicator_of_mem (show x i ∈ Set.Icc 0 (1 + R) from ⟨hx i, by linarith⟩), e]
      simp
    · rw [Set.indicator_of_mem (show x i ∈ Set.Ici 0 from hx i)]
  unfold density
  rw [← prod_erase_mul _ _ (mem_univ j), hj, Finset.prod_congr rfl hi, ← Real.exp_sum,
    ← Real.exp_add, Real.exp_le_exp, Finset.mul_sum]
  have hsum : ∑ i, d i * x i = ∑ i, (d i - a) * x i + ∑ i, a * x i := by
    simp_rw [sub_mul, sum_sub_distrib, sub_add_cancel]
  rw [hsum, ← sum_erase_add _ (fun i => (d i - a) * x i) (mem_univ j)]
  exact add_le_add_right (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hd j)) (hx j))) _

variable (μ : Measure (Fin n → ℝ)) [μ.IsAddHaarMeasure]

theorem change (e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    ∃ c : ℝ≥0, ∀ f : (Fin n → ℝ) → ℝ, Integrable f →
      Integrable (fun t => f (e t)) μ ∧
      (∫ t, f (e t) ∂μ) = c * ∫ y, f y := by
  haveI := e.isAddHaarMeasure_map μ
  let c := addHaarScalarFactor (μ.map e) volume
  have h : μ.map e = c • volume := isAddLeftInvariant_eq_smul _ _
  refine ⟨c, fun f hf => ?_⟩
  have hi : Integrable f (μ.map e) := by
    rw [h]
    exact hf.smul_measure_nnreal
  refine ⟨hi.comp_measurable e.continuous.measurable, ?_⟩
  rw [← integral_map e.continuous.measurable.aemeasurable hi.aestronglyMeasurable, h,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]


def face (C : Set (Fin n → ℝ)) (M H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) :=
  {x | x ∈ C ∧ H x = a * M x}

def faceRank (C : Set (Fin n → ℝ)) (M H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) :=
  Module.finrank ℝ (Submodule.span ℝ (face C M H a))

structure Chart (C : Set (Fin n → ℝ)) (M : (Fin n → ℝ) →ₗ[ℝ] ℝ) where
  v : Basis (Fin n) ℝ (Fin n → ℝ)
  ray : ∀ i, v i ∈ C
  unit : ∀ i, M (v i) = 1

variable {C : Set (Fin n → ℝ)} {M H : (Fin n → ℝ) →ₗ[ℝ] ℝ}

def critical (a : ℝ) (d : Fin n → ℝ) := Finset.univ.filter fun i => d i = a

theorem critical_le (B : Chart C M) (H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) :
    (critical a (H ∘ B.v)).card ≤ faceRank C M H a := by
  let S := critical a (H ∘ B.v)
  let W := Submodule.span ℝ (face C M H a)
  have hw (i : S) : B.v i ∈ W := by
    apply Submodule.subset_span
    exact ⟨B.ray i, by rw [B.unit, mul_one]; exact (Finset.mem_filter.mp i.property).2⟩
  let f : S → W := fun i => ⟨B.v i, hw i⟩
  have hf : LinearIndependent ℝ f := by
    apply LinearIndependent.of_comp W.subtype
    exact B.v.linearIndependent.comp (fun i : S => i.val) Subtype.val_injective
  simpa only [Fintype.card_coe] using hf.fintype_card_le_finrank

theorem pivot [Nonempty (Fin n)] (a : ℝ) (d : Fin n → ℝ) :
    ∃ j, free a d j ≤ (critical a d).card - 1 := by
  by_cases h : (critical a d).Nonempty
  · obtain ⟨j, hj⟩ := h
    refine ⟨j, le_of_eq ?_⟩
    rw [← Finset.card_erase_of_mem hj]
    unfold free critical
    congr 1
    ext
    simp [and_assoc, and_comm]
  · obtain ⟨j⟩ := ‹Nonempty (Fin n)›
    refine ⟨j, ?_⟩
    have hk (i : Fin n) : d i ≠ a := fun e => h ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, e⟩⟩
    simp [free, hk]

theorem expand (B : Chart C M) (H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    H x = ∑ i, (H ∘ B.v) i * B.v.equivFun x i := by
  have he := congrArg H (B.v.sum_repr x)
  rw [← he, _root_.map_sum]
  apply sum_congr rfl
  intro i _
  rw [_root_.map_smul, smul_eq_mul, mul_comm]
  rfl

theorem sum_height (B : Chart C M) (x : Fin n → ℝ) :
    M x = ∑ i, B.v.equivFun x i := by
  simpa only [Function.comp_apply, B.unit, one_mul] using expand B M x

def growth (a : ℝ) (b : ℕ) (R : ℝ) := Real.exp (a * R) * (1 + R) ^ (b - 1)

def slope (C : Set (Fin n → ℝ)) (M H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (a : ℝ) : Prop :=
  IsGreatest (H '' {x | x ∈ C ∧ M x = 1}) a


theorem local_bound [Nonempty (Fin n)] (B : Chart C M) (ha : 0 < a) (hs : slope C M H a) :
    ∃ c : ℝ, ∀ R : ℝ, 0 ≤ R → ∃ g : (Fin n → ℝ) → ℝ, Integrable g μ ∧
      (∀ t, 0 ≤ g t) ∧ (∀ t, (∀ i, 0 ≤ B.v.equivFun t i) → M t ≤ R → Real.exp (H t) ≤ g t) ∧
      (∫ t, g t ∂μ) ≤ c * growth a (faceRank C M H a) R := by
  let d := H ∘ B.v
  have hd (i : Fin n) : d i ≤ a :=
    hs.2 ⟨B.v i, ⟨B.ray i, B.unit i⟩, rfl⟩
  obtain ⟨j, hj⟩ := pivot a d
  have hfree := hj.trans (Nat.sub_le_sub_right (critical_le B H a) 1)
  let e := B.v.equivFun.toContinuousLinearEquiv.trans (shear j)
  obtain ⟨c, hc⟩ := change μ e
  refine ⟨|(c : ℝ) * weight a d j|, fun R hR => ?_⟩
  have hi : Integrable (density a R d j) := Integrable.fintype_prod (factor_integrable ha hd j)
  obtain ⟨hi', he⟩ := hc _ hi
  refine ⟨_, hi', fun t => density_nonneg a R d j _, ?_, ?_⟩
  · intro t ht ht'
    rw [expand B H t]
    exact dominates hd j (B.v.equivFun t) ht (by rwa [← sum_height B])
  · rw [he, density_integral ha hR hd, ← mul_assoc]
    unfold growth
    exact mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + R) hfree) (Real.exp_pos _).le)
      (by positivity) (abs_nonneg _)

def truncation (C : Set (Fin n → ℝ)) (M H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (R : ℝ) :=
  {t | t ∈ C ∧ M t ≤ R}.indicator (fun t => Real.exp (H t))

def integralCone (C : Set (Fin n → ℝ)) (M H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (R : ℝ) :=
  ∫ t, truncation C M H R t ∂μ

/-- A finite triangulation suffices even without face-to-face intersection
data. The full truncated integrand is bounded by the sum over the cover. -/
theorem full_bound {ι : Type} [Fintype ι] (B : ι → Chart C M)
    (cover : ∀ t ∈ C, ∃ j, ∀ i, 0 ≤ (B j).v.equivFun t i)
    (hC : IsClosed C) (ha : 0 < a) (hs : slope C M H a) :
    ∃ c : ℝ, ∀ R : ℝ, 0 ≤ R → Integrable (truncation C M H R) μ ∧
      |integralCone μ C M H R| ≤ c * growth a (faceRank C M H a) R := by
  haveI : Nonempty (Fin n) := by
    by_contra h
    obtain ⟨t, ⟨_, ht⟩, _⟩ := hs.1
    have h0 : t = 0 := funext fun i => (h ⟨i⟩).elim
    simp [h0] at ht
  choose c hc using fun j => local_bound μ (B j) ha hs
  refine ⟨∑ j, c j, fun R hR => ?_⟩
  choose g hi hn hp hb using fun j => hc j R hR
  have he (t : Fin n → ℝ) : 0 ≤ truncation C M H R t :=
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  have hle (t : Fin n → ℝ) : truncation C M H R t ≤ ∑ j, g j t := by
    unfold truncation
    by_cases ht : t ∈ {t | t ∈ C ∧ M t ≤ R}
    · rw [Set.indicator_of_mem ht]
      obtain ⟨j, hj⟩ := cover t ht.1
      exact (hp j t hj ht.2).trans (Finset.single_le_sum (fun i _ => hn i t) (mem_univ j))
    rw [Set.indicator_of_not_mem ht]
    exact Finset.sum_nonneg (fun i _ => hn i t)
  have hi' : Integrable (fun t => ∑ j, g j t) μ := integrable_finset_sum _ (fun i _ => hi i)
  have hm : MeasurableSet {t | t ∈ C ∧ M t ≤ R} :=
    (hC.inter (isClosed_le M.continuous_of_finiteDimensional continuous_const)).measurableSet
  have hf : Integrable (truncation C M H R) μ := hi'.mono'
    ((Real.continuous_exp.comp H.continuous_of_finiteDimensional).aestronglyMeasurable.indicator hm)
    (Eventually.of_forall fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (he t)]; exact hle t)
  refine ⟨hf, ?_⟩
  rw [integralCone, abs_of_nonneg (integral_nonneg he), Finset.sum_mul]
  refine (integral_mono hf hi' hle).trans ?_
  rw [integral_finset_sum _ (fun j _ => hi j)]
  exact Finset.sum_le_sum fun i _ => hb i

theorem rank_pos (hs : slope C M H a) : 0 < faceRank C M H a := by
  obtain ⟨x, ⟨hx, hm⟩, he⟩ := hs.1
  let W := Submodule.span ℝ (face C M H a)
  have hw : x ∈ W := Submodule.subset_span ⟨hx, by rw [hm, mul_one, he]⟩
  haveI : Nontrivial W := ⟨⟨⟨x, hw⟩, 0, fun h => by
    have h0 : x = 0 := congrArg Subtype.val h
    simp [h0] at hm⟩⟩
  exact Module.finrank_pos (R := ℝ) (M := W)

theorem bigO (μ : Measure (Fin n → ℝ)) [μ.IsAddHaarMeasure]
    {ι : Type} [Fintype ι] (B : ι → Chart C M)
    (cover : ∀ t ∈ C, ∃ j, ∀ i, 0 ≤ (B j).v.equivFun t i)
    (hC : IsClosed C) (ha : 0 < a) (hs : slope C M H a) :
    Asymptotics.IsBigO atTop (integralCone μ C M H) (growth a (faceRank C M H a)) := by
  obtain ⟨c, hc⟩ := full_bound μ B cover hC ha hs
  refine Asymptotics.IsBigO.of_bound c ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have h : 0 ≤ growth a (faceRank C M H a) R := by unfold growth; positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h]
  exact (hc R hR).2

/-- With no rays the normalized slice is empty, so there is no slope.
The integral is the mass of the origin for each nonnegative cutoff. -/
theorem zero_cone (μ : Measure (Fin n → ℝ)) [μ.IsAddHaarMeasure]
    (M H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hR : 0 ≤ R) :
    (¬ ∃ a, slope {0} M H a) ∧
    Integrable (truncation {0} M H R) μ ∧ integralCone μ {0} M H R = μ.real {0} := by
  have h : {t | t ∈ ({0} : Set (Fin n → ℝ)) ∧ M t ≤ R} = {0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    exact ⟨And.left, fun e => ⟨e, by simpa [e] using hR⟩⟩
  have he : truncation {0} M H R = Set.indicator {0} (fun _ => (1 : ℝ)) := by
    unfold truncation
    rw [h]
    ext x
    by_cases hx : x = 0 <;> simp [hx]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, ⟨x, ⟨hx, hm⟩, _⟩, _⟩
    simp [Set.mem_singleton_iff.mp hx] at hm
  · rw [he, integrable_indicator_iff (measurableSet_singleton _)]
    exact integrableOn_const.mpr (Or.inr measure_singleton_lt_top)
  · rw [integralCone, he, integral_indicator (measurableSet_singleton _), setIntegral_const]
    simp

theorem rank_zero (M H : (Fin 0 → ℝ) →ₗ[ℝ] ℝ) (hR : 0 ≤ R) :
    integralCone volume {0} M H R = 1 := by
  rw [(zero_cone volume M H hR).2.2]
  have he : ({0} : Set (Fin 0 → ℝ)) = Set.univ := Set.eq_univ_iff_forall.mpr
    (fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _))
  rw [he, measureReal_def, volume_pi, Measure.pi_univ]
  simp

/-- Affine independence in the normalized slice gives linear independence.
Applying the height to any relation shows its coefficients sum to zero. -/
theorem normalized_independent {t : Set (Fin n → ℝ)}
    (ht : ∀ x ∈ t, M x = 1) (hi : AffineIndependent ℝ ((↑) : t → Fin n → ℝ)) :
    LinearIndepOn ℝ id t := by
  change LinearIndependent ℝ ((↑) : t → Fin n → ℝ)
  rw [linearIndependent_iff']
  intro I w h
  apply hi.eq_zero_of_sum_eq_zero _ h
  have hu (x : t) : M x = 1 := ht x x.property
  simpa only [_root_.map_sum, _root_.map_smul, hu, smul_eq_mul, mul_one, map_zero] using
    congrArg M h

/-- Complete an independent subset to a basis using only the given rays. -/
theorem extend_chart {s : Finset (Fin n → ℝ)}
    (hs : (s : Set (Fin n → ℝ)) ⊆ C) (hu : ∀ x ∈ s, M x = 1)
    (hspan : Submodule.span ℝ (s : Set (Fin n → ℝ)) = ⊤)
    {t : Set (Fin n → ℝ)} (ht : t ⊆ (s : Set (Fin n → ℝ)))
    (hi : LinearIndepOn ℝ id t) :
    ∃ B : Chart C M, t ⊆ Set.range B.v ∧ Set.range B.v ⊆ (s : Set (Fin n → ℝ)) := by
  let u := hi.extend ht
  have hus : u ⊆ (s : Set (Fin n → ℝ)) := hi.extend_subset ht
  have htu : t ⊆ u := hi.subset_extend ht
  have hu' : LinearIndependent ℝ ((↑) : u → Fin n → ℝ) := hi.linearIndepOn_extend ht
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ((↑) : u → Fin n → ℝ)) := by
    rw [Subtype.range_coe, show Submodule.span ℝ u = ⊤ from
      (hi.span_extend_eq_span ht).trans hspan]
  letI := (s.finite_toSet.subset hus).fintype
  let b : Basis u ℝ (Fin n → ℝ) := Basis.mk hu' hsp
  have hc : Fintype.card u = n := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_pi, Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hc
  have hb (i : Fin n) : b.reindex e i ∈ s := by
    rw [Basis.reindex_apply, show b (e.symm i) = ↑(e.symm i) from Basis.mk_apply hu' hsp _]
    exact hus (e.symm i).property
  refine ⟨⟨b.reindex e, fun i => hs (hb i), fun i => hu _ (hb i)⟩, ?_, ?_⟩
  · intro x hx
    let y : u := ⟨x, htu hx⟩
    refine ⟨e y, ?_⟩
    change b.reindex e (e y) = x
    rw [Basis.reindex_apply, Equiv.symm_apply_apply]
    exact Basis.mk_apply hu' hsp y
  · rintro _ ⟨i, rfl⟩
    exact hb i

/-- A convex combination of a subset of the basis has nonnegative coordinates. -/
theorem chart_nonneg (B : Chart C M) {t : Set (Fin n → ℝ)} (ht : t ⊆ Set.range B.v)
    {x : Fin n → ℝ} (hx : x ∈ convexHull ℝ t) (i : Fin n) :
    0 ≤ B.v.equivFun x i := by
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i).comp B.v.equivFun.toLinearMap
  have h : t ⊆ {y | 0 ≤ f y} := by
    intro y hy
    obtain ⟨j, rfl⟩ := ht hy
    change 0 ≤ B.v.equivFun (B.v j) i
    rw [Basis.equivFun_self]
    split <;> simp
  exact convexHull_min h (convex_halfSpace_ge f.isLinear 0) hx

/-- No triangulation is needed as input. Every point lies in a simplicial cone
on generators, with zero allowed among its coordinates. The finite collection
is indexed by independent subsets, including the empty subset for the origin. -/
theorem generator_cover (s : Finset (Fin n → ℝ))
    (hs : (s : Set (Fin n → ℝ)) ⊆ C) (hu : ∀ x ∈ s, M x = 1)
    (hspan : Submodule.span ℝ (s : Set (Fin n → ℝ)) = ⊤)
    (hC : ∀ x ∈ C, x = 0 ∨ 0 < M x ∧ (M x)⁻¹ • x ∈ convexHull ℝ (s : Set (Fin n → ℝ))) :
    ∃ (ι : Type) (_ : Fintype ι) (B : ι → Chart C M),
      (∀ j, Set.range (B j).v ⊆ (s : Set (Fin n → ℝ))) ∧
      ∀ x ∈ C, ∃ j, ∀ i, 0 ≤ (B j).v.equivFun x i := by
  let T : Set (Set (Fin n → ℝ)) :=
    {t | t ⊆ (s : Set (Fin n → ℝ)) ∧ LinearIndepOn ℝ id t}
  have hf : T.Finite := s.finite_toSet.powerset.subset fun _ h => h.1
  choose B hB hS using fun t : T => extend_chart hs hu hspan t.property.1 t.property.2
  refine ⟨T, hf.fintype, B, hS, ?_⟩
  intro x hx
  rcases hC x hx with rfl | ⟨hp, hh⟩
  · refine ⟨⟨∅, Set.empty_subset _, linearIndepOn_empty ℝ id⟩, fun i => ?_⟩
    rw [map_zero]
    exact le_rfl
  rw [convexHull_eq_union] at hh
  simp only [exists_prop, Set.mem_iUnion] at hh
  obtain ⟨t, ht, hi, h⟩ := hh
  let j : T := ⟨↑t, ht, normalized_independent (M := M) (fun y hy => hu y (ht hy)) hi⟩
  refine ⟨j, fun i => ?_⟩
  have hv := chart_nonneg (B j) (hB j) h i
  rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul] at hv
  exact nonneg_of_mul_nonneg_right hv (inv_pos.mpr hp)

/-- The normalized generators determine the actual maximum on the whole
slice. There is no assumption on the number of maximizing rays. -/
theorem polyhedral (s : Finset (Fin n → ℝ)) (hc : IsClosed C)
    (hs : (s : Set (Fin n → ℝ)) ⊆ C) (hu : ∀ x ∈ s, M x = 1)
    (hspan : Submodule.span ℝ (s : Set (Fin n → ℝ)) = ⊤)
    (hC : ∀ x ∈ C, x = 0 ∨ 0 < M x ∧ (M x)⁻¹ • x ∈ convexHull ℝ (s : Set (Fin n → ℝ)))
    (hp : ∃ x ∈ s, 0 < H x) :
    ∃ a : ℝ, slope C M H a ∧ 0 < a ∧ 0 < faceRank C M H a ∧
      (∀ R, 0 ≤ R → Integrable (truncation C M H R) μ) ∧
      Asymptotics.IsBigO atTop (integralCone μ C M H) (growth a (faceRank C M H a)) := by
  obtain ⟨x, hx, hx'⟩ := hp
  obtain ⟨m, hm, hm'⟩ := Finset.exists_max_image s H ⟨x, hx⟩
  have hmax : slope C M H (H m) := by
    refine ⟨⟨m, ⟨hs hm, hu m hm⟩, rfl⟩, ?_⟩
    rintro _ ⟨y, ⟨hy, hmy⟩, rfl⟩
    rcases hC y hy with rfl | ⟨_, hy'⟩
    · simp at hmy
    rw [hmy, inv_one, one_smul] at hy'
    exact convexHull_min (show (s : Set (Fin n → ℝ)) ⊆ {z | H z ≤ H m} from fun z hz => hm' z hz)
      (convex_halfSpace_le H.isLinear (H m)) hy'
  have ha := hx'.trans_le (hm' x hx)
  obtain ⟨ι, _, B, _, cover⟩ := generator_cover s hs hu hspan hC
  obtain ⟨_, hb⟩ := full_bound μ B cover hc ha hmax
  exact ⟨_, hmax, ha, rank_pos hmax, fun R hR => (hb R hR).1, bigO μ B cover hc ha hmax⟩

/-- For an ambient Haar measure a cone in a proper subspace is null.
A lattice normalization within the span is a different measure. -/
theorem proper_span (h : Submodule.span ℝ C ≠ ⊤) (M H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (R : ℝ) :
    integralCone μ C M H R = 0 := by
  have hn : μ {t | t ∈ C ∧ M t ≤ R} = 0 :=
    measure_mono_null (fun _ ht => Submodule.subset_span ht.1) (addHaar_submodule μ _ h)
  unfold integralCone truncation
  have he : ∀ᵐ t ∂μ, t ∉ {t | t ∈ C ∧ M t ≤ R} := by simpa [ae_iff] using hn
  exact integral_eq_zero_of_ae (he.mono fun _ ht => Set.indicator_of_not_mem ht _)

end
end Manin.TruncatedCone
