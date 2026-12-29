import HilbertHarmonicCubeTransfer
import HilbertHarmonicModelMoments
import Mathlib.MeasureTheory.Constructions.Pi

/-! §30, lines 7025–7029 (with the statement at 5114–5123). The model
law w_q dμ_ST has the same null sets as dμ_ST, which has no atoms and
charges every nonempty open set. Hence a box of intervals with nonempty
interior is a continuity set of positive mass for the product ν_P, and
the conditional lower bound of the cube transfer applies to it. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter Topology Finset Polynomial MeasureTheory QuadraticTwists.Moments
open QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical
open scoped Classical
set_option maxHeartbeats 1300000

/-- The Sato–Tate measure has no atoms. -/
theorem harmonic_sato_tate_point (x : (Set.Icc (-2:ℝ) 2)) : satoTate {x} = 0 := by
  rw [satoTate,Measure.map_apply stCoord_continuous.measurable (measurableSet_singleton x)]
  apply withDensity_absolutelyContinuous
  rw [Measure.restrict_apply (stCoord_continuous.measurable (measurableSet_singleton x))]
  apply Set.Subsingleton.measure_zero
  intro s hs t ht
  have e : Real.cos s = Real.cos t := by
    have h := congrArg Subtype.val (hs.1.trans ht.1.symm)
    simp only [stCoord] at h
    linarith
  exact Real.injOn_cos ⟨hs.2.1.le,hs.2.2⟩ ⟨ht.2.1.le,ht.2.2⟩ e

/-- The Sato–Tate measure has full support. -/
theorem harmonic_sato_tate_open {U : Set (Set.Icc (-2:ℝ) 2)} (ho : IsOpen U) (hn : U.Nonempty) :
    0 < satoTate U := by
  obtain ⟨x,hx⟩ := hn
  have hV : IsOpen (stCoord ⁻¹' U) := ho.preimage stCoord_continuous
  have hxa : x.val/2 ∈ Set.Icc (-1:ℝ) 1 := by
    constructor <;> linarith [x.property.1,x.property.2]
  have ht : Real.arccos (x.val/2) ∈ stCoord ⁻¹' U := by
    have e : stCoord (Real.arccos (x.val/2)) = x := by
      apply Subtype.ext
      simp only [stCoord]
      rw [Real.cos_arccos hxa.1 hxa.2]
      ring
    rw [Set.mem_preimage,e]
    exact hx
  have hc : Real.arccos (x.val/2) ∈ closure (Set.Ioo 0 Real.pi) := by
    rw [closure_Ioo Real.pi_pos.ne]
    exact ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hW : (stCoord ⁻¹' U ∩ Set.Ioo 0 Real.pi).Nonempty :=
    mem_closure_iff.mp hc _ hV ht
  have hp : 0 < volume (stCoord ⁻¹' U ∩ Set.Ioo 0 Real.pi) :=
    (hV.inter isOpen_Ioo).measure_pos volume hW
  apply pos_iff_ne_zero.mpr
  intro hz
  rw [satoTate,Measure.map_apply stCoord_continuous.measurable ho.measurableSet,
    withDensity_apply_eq_zero'
      stWeight_continuous.measurable.ennreal_ofReal.aemeasurable,
    Measure.restrict_apply' measurableSet_Ioc] at hz
  refine hp.ne' (measure_mono_null ?_ hz)
  intro t ht
  refine ⟨⟨?_,ht.1⟩,ht.2.1,ht.2.2.le⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi ht.2.1 ht.2.2
  have hw : 0 < stWeight t := by unfold stWeight; positivity
  exact (ENNReal.ofReal_pos.mpr hw).ne'

/-- The weight w_q is positive, so the model and Sato–Tate laws have the
same null sets. -/
theorem harmonic_model_null_iff {q : ℕ} (hq : 2 ≤ q) (s : Set (Set.Icc (-2:ℝ) 2)) :
    harmonicModel q s = 0 ↔ satoTate s = 0 := by
  rw [harmonicModel,withDensity_apply_eq_zero'
    (harmonic_density_continuous hq).measurable.ennreal_ofReal.aemeasurable]
  have e : {x : (Set.Icc (-2:ℝ) 2) | ENNReal.ofReal (densityAt q x.val) ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (harmonic_density_pos hq x)).ne'
  rw [e,Set.univ_inter]

/-- An interval with endpoints a < b in [−2,2], open, closed or half-open,
is a continuity set of positive mass for w_q dμ_ST. -/
theorem harmonic_model_interval {q : ℕ} (hq : 2 ≤ q) {a b : ℝ} (hab : a < b)
    (ha : -2 ≤ a) (hb : b ≤ 2) (J : Set (Set.Icc (-2:ℝ) 2))
    (inner : ∀ x : (Set.Icc (-2:ℝ) 2), a < x.val → x.val < b → x ∈ J)
    (outer : ∀ x ∈ J, a ≤ x.val ∧ x.val ≤ b) :
    harmonicModel q (frontier J) = 0 ∧ 0 < harmonicModel q J := by
  let O : Set (Set.Icc (-2:ℝ) 2) := {x | a < x.val ∧ x.val < b}
  let C : Set (Set.Icc (-2:ℝ) 2) := {x | a ≤ x.val ∧ x.val ≤ b}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hC : IsClosed C :=
    (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
  have hOJ : O ⊆ J := fun x hx => inner x hx.1 hx.2
  have hJC : J ⊆ C := fun x hx => outer x hx
  let A : (Set.Icc (-2:ℝ) 2) := ⟨a,ha,by linarith⟩
  let B : (Set.Icc (-2:ℝ) 2) := ⟨b,by linarith,hb⟩
  constructor
  · rw [harmonic_model_null_iff hq]
    have hs : frontier J ⊆ {A} ∪ {B} := by
      intro x hx
      have hc : x ∈ C := closure_minimal hJC hC hx.1
      have hno : x ∉ O := fun h => hx.2 (interior_maximal hOJ hO h)
      by_cases h1 : a < x.val
      · right
        have h2 : ¬ x.val < b := fun h => hno ⟨h1,h⟩
        exact Subtype.ext (le_antisymm hc.2 (not_lt.mp h2))
      · left
        exact Subtype.ext (le_antisymm (not_lt.mp h1) hc.1)
    exact measure_mono_null hs
      (measure_union_null (harmonic_sato_tate_point A) (harmonic_sato_tate_point B))
  · have hne : O.Nonempty :=
      ⟨⟨(a+b)/2,by linarith,by linarith⟩,by show a < (a+b)/2; linarith,
        by show (a+b)/2 < b; linarith⟩
    have hp : 0 < harmonicModel q O := by
      apply pos_iff_ne_zero.mpr
      rw [Ne,harmonic_model_null_iff hq]
      exact (harmonic_sato_tate_open hO hne).ne'
    exact hp.trans_le (measure_mono hOJ)

/-- A finite box of continuity sets is a continuity set of the product. -/
theorem harmonic_box_frontier {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)] (J : ∀ i, Set (X i))
    (h : ∀ i, ν i (frontier (J i)) = 0) :
    Measure.pi ν (frontier (Set.pi Set.univ J)) = 0 := by
  have hs : frontier (Set.pi Set.univ J) ⊆ ⋃ i, Function.eval i ⁻¹' frontier (J i) := by
    intro x hx
    rw [frontier,closure_pi_set,interior_pi_set Set.finite_univ] at hx
    by_contra hn
    apply hx.2
    intro i _
    by_contra hi
    exact hn (Set.mem_iUnion.mpr ⟨i,hx.1 i (Set.mem_univ i),hi⟩)
  refine measure_mono_null hs ((measure_iUnion_null_iff).mpr fun i => ?_)
  exact Measure.pi_eval_preimage_null ν (h i)

variable {ι : Type} [Fintype ι]
variable (μ : ℕ → Measure (ι → (Set.Icc (-2:ℝ) 2))) [∀ n, IsFiniteMeasure (μ n)]
    (q : ι → ℕ) (hq : ∀ i, 2 ≤ q i) (c : ℝ)
    (hc : 0 ≤ c) (M : ℝ) (mass : ∀ᶠ n in atTop, (μ n).real Set.univ ≤ M)
    (tests : ∀ p : ι → ℝ[X],
      Lower (fun n => ∫ x : (ι → (Set.Icc (-2:ℝ) 2)), ∏ i, ((p i).eval (x i : ℝ))^2 ∂μ n)
        (c * ∫ x : (ι → (Set.Icc (-2:ℝ) 2)), ∏ i, ((p i).eval (x i : ℝ))^2
          ∂Measure.pi fun i => harmonicModel (q i)))

include hq hc mass tests in
/-- Conditioning on a box of Hecke eigenvalues: if the spectral masses
dominate c times the product model on products of polynomial squares,
then the fraction of mass in a box of intervals with nonempty interior
is eventually above every number below c, whenever the denominators tend
to the positive model mass of the box. -/
theorem harmonic_box_conditional (a b : ι → ℝ) (hab : ∀ i, a i < b i)
    (ha : ∀ i, -2 ≤ a i) (hb : ∀ i, b i ≤ 2) (J : ι → Set (Set.Icc (-2:ℝ) 2))
    (inner : ∀ i, ∀ x : (Set.Icc (-2:ℝ) 2), a i < x.val → x.val < b i → x ∈ J i)
    (outer : ∀ i, ∀ x ∈ J i, a i ≤ x.val ∧ x.val ≤ b i) (d : ℕ → ℝ)
    (hd : Tendsto d atTop (𝓝 (∏ i, (harmonicModel (q i)).real (J i)))) :
    0 < ∏ i, (harmonicModel (q i)).real (J i) ∧
    Lower (fun n => (μ n).real (Set.pi Set.univ J) / d n) c := by
  haveI (i : ι) : IsProbabilityMeasure (harmonicModel (q i)) := harmonic_model_probability (hq i)
  have hi (i : ι) := harmonic_model_interval (hq i) (hab i) (ha i) (hb i) (J i) (inner i) (outer i)
  have e : (Measure.pi fun i => harmonicModel (q i)).real (Set.pi Set.univ J) =
      ∏ i, (harmonicModel (q i)).real (J i) := by
    simp only [Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
  have hp : 0 < ∏ i, (harmonicModel (q i)).real (J i) :=
    Finset.prod_pos fun i _ => ENNReal.toReal_pos (hi i).2.ne' (measure_ne_top _ _)
  refine ⟨hp,?_⟩
  exact harmonic_cube_conditional μ (Measure.pi fun i => harmonicModel (q i)) c hc M mass tests
    (Set.pi Set.univ J) (harmonic_box_frontier _ J fun i => (hi i).1) (e ▸ hp) d (e ▸ hd)

end QuadraticTwists.Hilbert.Hecke
