import Manin.HomPeriodComplex
import Manin.HomQuadricHaarNormalization

/-! Measurable lifts for U = T\SL₂, and the exact meaning of `HomMeasurableLift`.

U is the quadric of 2 × 2 matrices of trace one and determinant zero, with M·g = g⁻¹Mg and
z₀ = diag(1, 0), as in `HomQuadricOrbitHeightInstance`. A lift of (y, a) is an element g with
z₀·g = y and character coordinate a(g) = a.

* `hom_qml_lift_iff`: `HomMeasurableLift` says that the attained pairs have measurable lifts
  (`HomQmlLift`), and that every a occurs over every point of the orbit.
* `hom_qml_period_measurable`: the measurability of the periods, from `HomQmlLift`.
* `hom_qml_charts`: the partition of U(K) into two charts, with an explicit section on each.
* `hom_qml_local_pairs`, `hom_qml_adelic_pairs`: a occurs if and only if it is a value of Log. The
  condition does not depend on y.
* `hom_qml_number_field_local`: at a place v of a number field, `HomMeasurableLift` holds if and
  only if v is infinite. At a finite place w the coordinates are the multiples of log N(w).
* `hom_qml_number_field`: on U(𝔸) over a number field `HomMeasurableLift` holds, for every family of
  rational points.

The section `homQhnLift`, its adelic form `homQhnSection` and their measurability are those of
`HomQuadricHaarNormalization`. No measure on a quotient, no averaging over covers and no part of
Proposition 13.1 is treated. -/

namespace Manin

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal

/-! ### The attained pairs and the corrected interface -/

section Interface

variable {O Y G Z : Type*}

/-- The pairs (y, a) that come from one g: y = z·g and a = a_z(g). -/
def homQmlPairs (act : G → Y) (chr : G → Z) : Set (Y × Z) := range fun g => (act g, chr g)

/-- **Lifts of the attained pairs.** For every z there is a measurable σ such that σ(y, a) is a lift
of (y, a) whenever (y, a) has a lift. This is `HomMeasurableLift` without the demand that every a
occurs over every y of the orbit. -/
def HomQmlLift [MeasurableSpace G] [MeasurableSpace Y] [MeasurableSpace Z] (act : O → G → Y)
    (chr : O → G → Z) : Prop :=
  ∀ z, ∃ σ : Y × Z → G, Measurable σ ∧
    ∀ w ∈ homQmlPairs (act z) (chr z), act z (σ w) = w.1 ∧ chr z (σ w) = w.2

variable [MeasurableSpace G] [MeasurableSpace Y] [MeasurableSpace Z] {act : O → G → Y}
  {chr : O → G → Z}

/-- **What `HomMeasurableLift` says.** It is the corrected interface together with the statement
that over every y of the orbit every coordinate a is attained. -/
theorem hom_qml_lift_iff : HomMeasurableLift act chr ↔
    HomQmlLift act chr ∧ ∀ z, homQmlPairs (act z) (chr z) = range (act z) ×ˢ univ := by
  constructor
  · intro h
    refine ⟨fun z => ?_, fun z => ?_⟩
    · obtain ⟨σ, hm, hl⟩ := h z
      refine ⟨σ, hm, ?_⟩
      rintro _ ⟨g, rfl⟩
      exact hl _ ⟨g, rfl⟩ _
    · obtain ⟨σ, -, hl⟩ := h z
      ext ⟨y, a⟩
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨⟨g, congrArg Prod.fst hg⟩, trivial⟩
      · rintro ⟨hy, -⟩
        exact ⟨σ (y, a), Prod.ext (hl y hy a).1 (hl y hy a).2⟩
  · rintro ⟨h, hp⟩ z
    obtain ⟨σ, hm, hl⟩ := h z
    refine ⟨σ, hm, fun y hy a => hl (y, a) ?_⟩
    rw [hp z]
    exact ⟨hy, trivial⟩

/-- Under the hypotheses of `hom_model_measurable` the set of attained pairs is measurable. -/
theorem hom_qml_pairs_measurable (hΩ : ∀ z, MeasurableSet (range (act z)))
    (hσ : HomMeasurableLift act chr) (z : O) : MeasurableSet (homQmlPairs (act z) (chr z)) := by
  rw [(hom_qml_lift_iff.mp hσ).2 z]
  exact (hΩ z).prod MeasurableSet.univ

/-- **The consequence that the users of the interface need.** If the attained pairs have measurable
lifts and form a measurable set, then the periods are jointly measurable in (y, a). By
`hom_qml_lift_iff` and `hom_qml_pairs_measurable` this contains `hom_model_measurable`. -/
theorem hom_qml_period_measurable [Group G] [AddCommGroup Z] {X : Type*} {H Q : O → Type*}
    [∀ z, Group (H z)] [∀ z, MeasurableSpace (Q z)] {p : G → X} (D : HomPeriodModel act chr p H Q)
    [MeasurableSpace X] [MeasurableMul₂ G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hA : ∀ z, MeasurableSet (homQmlPairs (act z) (chr z))) (hσ : HomQmlLift act chr)
    (hp : Measurable p) {Ψ : X → E} (hΨ : Measurable Ψ) (z : O) :
    Measurable (Function.uncurry (D.period Ψ z)) := by
  classical
  haveI := D.probability z
  obtain ⟨σ, hm, hl⟩ := hσ z
  have h1 : Measurable fun w : (Y × Z) × Q z => Ψ (p (D.ι z (D.s z w.2).val * σ w.1)) :=
    hΨ.comp (hp.comp (((D.measurable_section z).comp measurable_snd).mul (hm.comp measurable_fst)))
  have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := D.π z)).measurable
  have he : Function.uncurry (D.period Ψ z) = (homQmlPairs (act z) (chr z)).indicator
      fun w : Y × Z => ∫ x, Ψ (p (D.ι z (D.s z x).val * σ w)) ∂D.π z := by
    funext ⟨y, a⟩
    by_cases hw : (y, a) ∈ homQmlPairs (act z) (chr z)
    · rw [indicator_of_mem hw, Function.uncurry_apply_pair]
      obtain ⟨h3, h4⟩ := hl _ hw
      have h5 := hom_model_period D Ψ z (σ (y, a))
      rw [h3, h4] at h5
      exact h5
    · rw [indicator_of_not_mem hw, Function.uncurry_apply_pair, HomPeriodModel.period, dif_neg]
      rintro ⟨g, h3, h4⟩
      exact hw ⟨g, Prod.ext h3 h4⟩
  rw [he]
  exact h2.indicator (hA z)

/-- If act_z(g) = act₀(k_z g) and a_z(g) = a₀(k_z g), the attained pairs at z are those of the base
point, and lifts at the base point give lifts at every z. -/
theorem hom_qml_translate [Group G] [MeasurableMul₂ G] {act₀ : G → Y} {chr₀ : G → Z} (k : O → G)
    (h1 : ∀ z g, act z g = act₀ (k z * g)) (h2 : ∀ z g, chr z g = chr₀ (k z * g)) :
    (∀ z, homQmlPairs (act z) (chr z) = homQmlPairs act₀ chr₀) ∧
      (HomQmlLift (fun _ : Unit => act₀) (fun _ => chr₀) → HomQmlLift act chr) := by
  have h3 (z : O) : homQmlPairs (act z) (chr z) = homQmlPairs act₀ chr₀ := by
    ext w
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨k z * g, by simp only [h1, h2]⟩
    · rintro ⟨g, rfl⟩
      exact ⟨(k z)⁻¹ * g, by simp only [h1, h2, mul_inv_cancel_left]⟩
  refine ⟨h3, fun h z => ?_⟩
  obtain ⟨σ, hm, hl⟩ := h ()
  refine ⟨fun w => (k z)⁻¹ * σ w, hm.const_mul _, fun w hw => ?_⟩
  rw [h1, h2, mul_inv_cancel_left]
  exact hl w (h3 z ▸ hw)

end Interface

/-! ### Lifts from a section and a section of Log -/

section Lift

variable {O Y G T Z : Type*} [Group G] [Group T] [AddCommGroup Z] {act : G → Y} {chr : G → Z}
  {σ : Y → G} (ι : T →* G) (L : T →* Multiplicative Z)

/-- The lift ι(d(a(σ(y)) − a)) σ(y) of (y, a), for a section σ of the orbit map and a map d. The
argument of d contains a(σ(y)), since the section does not have character coordinate zero. -/
def homQmlMap (chr : G → Z) (σ : Y → G) (d : Z → T) (w : Y × Z) : G :=
  ι (d (chr (σ w.1) - w.2)) * σ w.1

variable (hσ : ∀ y, act (σ y) = y) (hfib : ∀ g g', act g' = act g ↔ ∃ t, ι t * g = g')
  (hshift : ∀ t g, chr (ι t * g) = chr g - (L t).toAdd)

include hσ hfib hshift

/-- (y, a) has a lift if and only if a(σ(y)) − a is a value of Log. -/
theorem hom_qml_pair_iff (y : Y) (a : Z) :
    (y, a) ∈ homQmlPairs act chr ↔ ∃ t, (L t).toAdd = chr (σ y) - a := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨t, ht⟩ := (hfib (σ y) g).mp ((congrArg Prod.fst hg).trans (hσ y).symm)
    refine ⟨t, ?_⟩
    have h1 : chr g = a := congrArg Prod.snd hg
    rw [← h1, ← ht, hshift, sub_sub_cancel]
  · rintro ⟨t, ht⟩
    exact ⟨ι t * σ y, Prod.ext (((hfib _ _).mpr ⟨t, rfl⟩).trans (hσ y))
      (by show chr (ι t * σ y) = a; rw [hshift, ht, sub_sub_cancel])⟩

/-- If every a(g) is a value of Log, then the attained pairs are exactly the (y, a) with a a value
of Log. The condition on a does not depend on y. -/
theorem hom_qml_pairs_eq (hv : ∀ g, ∃ t, (L t).toAdd = chr g) :
    homQmlPairs act chr = univ ×ˢ range fun t => (L t).toAdd := by
  ext ⟨y, a⟩
  rw [hom_qml_pair_iff ι L hσ hfib hshift]
  obtain ⟨s, hs⟩ := hv (σ y)
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨trivial, t⁻¹ * s, ?_⟩
    simp [ht, hs]
  · rintro ⟨-, t, ht⟩
    refine ⟨s * t⁻¹, ?_⟩
    have h1 : (L t).toAdd = a := ht
    simp [h1, hs, sub_eq_add_neg]

/-- The map is a lift of (y, a) if d is a section of Log at a(σ(y)) − a. -/
theorem hom_qml_map_lift {d : Z → T} (y : Y) (a : Z)
    (hd : (L (d (chr (σ y) - a))).toAdd = chr (σ y) - a) :
    act (homQmlMap ι chr σ d (y, a)) = y ∧ chr (homQmlMap ι chr σ d (y, a)) = a :=
  ⟨((hfib _ _).mpr ⟨_, rfl⟩).trans (hσ y), by
    show chr (ι _ * σ y) = a
    rw [hshift, hd, sub_sub_cancel]⟩

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableSpace Y] [MeasurableSpace T]
  [MeasurableSpace Z] [MeasurableSub₂ Z] (hι : Measurable ι) (hm : Measurable σ)
  (hc : Measurable chr)

include hι hm hc

/-- A measurable map d with Log(d(b)) = b for all values b of Log gives lifts of all attained
pairs. -/
theorem hom_qml_lift_of {d : Z → T} (hd : Measurable d)
    (hL : ∀ t, (L (d (L t).toAdd)).toAdd = (L t).toAdd) :
    HomQmlLift (fun _ : O => act) fun _ => chr := by
  refine fun _ => ⟨homQmlMap ι chr σ d, ?_, fun w hw => ?_⟩
  · have h1 : Measurable fun w : Y × Z => σ w.1 := hm.comp measurable_fst
    exact (hι.comp (hd.comp ((hc.comp h1).sub measurable_snd))).mul h1
  · obtain ⟨t, ht⟩ := (hom_qml_pair_iff ι L hσ hfib hshift w.1 w.2).mp hw
    exact hom_qml_map_lift ι L hσ hfib hshift w.1 w.2 (by rw [← ht, hL])

/-- If Log has countably many values, every choice of preimages is measurable, and the attained
pairs have measurable lifts. -/
theorem hom_qml_lift_countable [MeasurableSingletonClass Z]
    (hL : (range fun t => (L t).toAdd).Countable) :
    HomQmlLift (fun _ : O => act) fun _ => chr := by
  classical
  let d : Z → T := fun b => if h : ∃ t, (L t).toAdd = b then h.choose else 1
  refine hom_qml_lift_of (d := d) ι L hσ hfib hshift hι hm hc ?_ fun t => ?_
  · refine (measurable_const (a := (1 : T))).measurable_of_countable_ne (hL.mono fun b hb => ?_)
    by_contra h
    have h1 : d b = 1 := dif_neg h
    exact hb h1.symm
  · have h : ∃ s, (L s).toAdd = (L t).toAdd := ⟨t, rfl⟩
    show (L (d (L t).toAdd)).toAdd = _
    rw [show d (L t).toAdd = h.choose from dif_pos h]
    exact h.choose_spec

omit hι in
/-- **When the original interface holds.** For a transitive action with a measurable section,
`HomMeasurableLift` is equivalent to the existence of a measurable section d of Log on all of Z. -/
theorem hom_qml_lift_iff_log [Nonempty O] (he : MeasurableEmbedding ι) :
    HomMeasurableLift (fun _ : O => act) (fun _ => chr) ↔
      ∃ d : Z → T, Measurable d ∧ ∀ b, (L (d b)).toAdd = b := by
  constructor
  · intro h
    obtain ⟨τ, h1, h2⟩ := h (Classical.arbitrary O)
    have h3 (b : Z) := h2 (act 1) ⟨1, rfl⟩ (chr 1 - b)
    have h4 (b : Z) : ∃ t, ι t = τ (act 1, chr 1 - b) := by
      obtain ⟨t, ht⟩ := (hfib 1 _).mp (h3 b).1
      exact ⟨t, by rw [← ht, mul_one]⟩
    choose d hd using h4
    refine ⟨d, he.measurable_comp_iff.mp ?_, fun b => ?_⟩
    · have h5 : ι ∘ d = fun b => τ (act 1, chr 1 - b) := funext hd
      rw [h5]
      exact h1.comp (measurable_const.prodMk (measurable_const.sub measurable_id))
    · have h5 := hshift (d b) 1
      have h6 : chr (τ (act 1, chr 1 - b)) = chr 1 - b := (h3 b).2
      rw [mul_one, hd, h6] at h5
      exact (sub_right_injective h5).symm
  · rintro ⟨d, hd, hL⟩
    refine hom_qml_lift_iff.mpr ⟨hom_qml_lift_of ι L hσ hfib hshift he.measurable hm hc hd
      fun t => hL _, fun _ => ?_⟩
    ext ⟨y, a⟩
    have h1 : range act = univ := eq_univ_of_forall fun y => ⟨σ y, hσ y⟩
    rw [hom_qml_pair_iff ι L hσ hfib hshift, h1, univ_prod_univ]
    exact ⟨fun _ => trivial, fun _ => ⟨_, hL _⟩⟩

end Lift

/-! ### The charts and the sections at one place -/

section Charts

open Matrix MulOpposite
open scoped RightActions

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K]

/-- The two charts of the quadric: |M₁₁| ≤ |M₀₀|, and |M₀₀| < |M₁₁|. -/
def homQmlChart (K : Type*) [NontriviallyNormedField K] [ProperSpace K] :
    Fin 2 → Set (HomOhcQuadric K) :=
  ![{M | homLmjAbs (M.1 1 1) ≤ homLmjAbs (M.1 0 0)},
    {M | homLmjAbs (M.1 0 0) < homLmjAbs (M.1 1 1)}]

/-- The matrix of the section on each chart. Its first row is the row i of M, and it divides by M_ii
only. -/
def homQmlMatrix {k : Type*} [Field k] :
    Fin 2 → Matrix (Fin 2) (Fin 2) k → Matrix (Fin 2) (Fin 2) k :=
  ![fun A => !![A 0 0, A 0 1; -(A 1 0 / A 0 0), 1], fun A => !![A 1 0, A 1 1; -1, A 0 1 / A 1 1]]

omit [ProperSpace K] in
/-- The matrix of the section depends continuously on A, where A_ii ≠ 0. -/
theorem hom_qml_matrix_continuous (i : Fin 2) :
    ContinuousOn (homQmlMatrix (k := K) i) {A | A i i ≠ 0} := by
  have h (j l : Fin 2) (s : Set (Matrix (Fin 2) (Fin 2) K)) :
      ContinuousOn (fun A : Matrix (Fin 2) (Fin 2) K => A j l) s :=
    (continuous_id.matrix_elem j l).continuousOn
  refine continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun l => ?_
  fin_cases i <;> fin_cases j <;> fin_cases l
  · exact h 0 0 _
  · exact h 0 1 _
  · exact ((h 1 0 _).div (h 0 0 _) fun _ hA => hA).neg
  · exact continuousOn_const
  · exact h 1 0 _
  · exact h 1 1 _
  · exact continuousOn_const
  · exact (h 0 1 _).div (h 1 1 _) fun _ hA => hA

/-- On the chart i the diagonal entry M_ii is not zero, and the section `homQhnLift` is given by the
matrix i. -/
theorem hom_qml_chart_lift (i : Fin 2) {M : HomOhcQuadric K} (hM : M ∈ homQmlChart K i) :
    M.1 i i ≠ 0 ∧ (homQhnLift M).1 = homQmlMatrix i M.1 := by
  fin_cases i
  · have h : homLmjAbs (M.1 1 1) ≤ homLmjAbs (M.1 0 0) := hM
    refine ⟨(hom_qhn_diag_ne M).1 h, ?_⟩
    simp only [homQhnLift, h, dif_pos]
    rfl
  · have h : ¬ homLmjAbs (M.1 1 1) ≤ homLmjAbs (M.1 0 0) := not_le.mpr hM
    refine ⟨(hom_qhn_diag_ne M).2 h, ?_⟩
    simp only [homQhnLift, h, dif_neg, not_false_eq_true]
    rfl

/-- On each chart the section is continuous, for the topologies of the entries. -/
theorem hom_qml_lift_continuous (i : Fin 2) :
    letI : TopologicalSpace (HomOhcQuadric K) := .induced Subtype.val inferInstance
    letI : TopologicalSpace (SpecialLinearGroup (Fin 2) K) := .induced Subtype.val inferInstance
    ContinuousOn (homQhnLift (K := K)) (homQmlChart K i) := by
  letI : TopologicalSpace (HomOhcQuadric K) := .induced Subtype.val inferInstance
  letI : TopologicalSpace (SpecialLinearGroup (Fin 2) K) := .induced Subtype.val inferInstance
  have h1 : Topology.IsInducing (Subtype.val : SpecialLinearGroup (Fin 2) K → _) := ⟨rfl⟩
  refine h1.continuousOn_iff.mpr ?_
  have h2 : ContinuousOn (fun M : HomOhcQuadric K => homQmlMatrix i M.1) (homQmlChart K i) :=
    (hom_qml_matrix_continuous i).comp continuous_induced_dom.continuousOn
      fun M hM => (hom_qml_chart_lift i hM).1
  exact h2.congr fun M hM => (hom_qml_chart_lift i hM).2

variable [MeasurableSpace K] [BorelSpace K]

/-- The σ-algebras on U(K) and SL₂(K) are the Borel σ-algebras for the topologies of the entries. -/
theorem hom_qml_borel :
    (inferInstance : MeasurableSpace (HomOhcQuadric K)) =
        @borel _ (.induced Subtype.val inferInstance) ∧
      (inferInstance : MeasurableSpace (SpecialLinearGroup (Fin 2) K)) =
        @borel _ (.induced Subtype.val inferInstance) := by
  have h1 : (inferInstance : MeasurableSpace (Fin 2 → Fin 2 → K)) = borel _ :=
    BorelSpace.measurable_eq
  constructor
  · show MeasurableSpace.comap (fun M : HomOhcQuadric K => (fun i j => M.1 i j : Fin 2 → Fin 2 → K))
      inferInstance = _
    rw [h1, ← borel_comap]
    rfl
  · show MeasurableSpace.comap (fun M : SpecialLinearGroup (Fin 2) K =>
      (fun i j => M.1 i j : Fin 2 → Fin 2 → K)) inferInstance = _
    rw [h1, ← borel_comap]
    rfl

/-- **The finite Borel partition into charts with explicit sections**, over every local field K.

1. The charts are measurable, disjoint, and cover U(K).
2. σ is measurable on U(K), and z₀·σ(M) = M. On the chart i it is the matrix i.
3. Right translation by h changes σ by an element of T on the left: σ(M·h) = ι(t) σ(M) h.
4. At a nonarchimedean place σ maps integral points to integral matrices. -/
theorem hom_qml_charts :
    (∀ i, MeasurableSet (homQmlChart K i)) ∧ Disjoint (homQmlChart K 0) (homQmlChart K 1) ∧
      ⋃ i, homQmlChart K i = univ ∧
    Measurable (homQhnLift (K := K)) ∧
    (∀ M : HomOhcQuadric K, (homOhcBase K).pt <• homQhnLift M = M) ∧
    (∀ i, ∀ M ∈ homQmlChart K i, M.1 i i ≠ 0 ∧ (homQhnLift M).1 = homQmlMatrix i M.1) ∧
    (∀ (M : HomOhcQuadric K) (h : SpecialLinearGroup (Fin 2) K),
      ∃ t, homQhnLift (M <• h) = homQohTorus K t * (homQhnLift M * h)) ∧
    (HomQhnUltra K → ∀ M : HomOhcQuadric K, HomOhcIntegral homLmjAbs M.1 →
      HomOhcIntegral homLmjAbs (homQhnLift M).1) := by
  have h1 (i : Fin 2) : Measurable fun M : HomOhcQuadric K => homLmjAbs (M.1 i i) :=
    hom_lmj_abs_measurable.comp (hom_rmj_entry i i)
  refine ⟨fun i => ?_, ?_, ?_, hom_qhn_lift_measurable, hom_qhn_lift_act,
    fun i M hM => hom_qml_chart_lift i hM, fun M h => ?_,
    fun hu M hM => hom_qhn_lift_integral hu hM⟩
  · fin_cases i
    · exact measurableSet_le (h1 1) (h1 0)
    · exact measurableSet_lt (h1 0) (h1 1)
  · exact disjoint_left.mpr fun M h2 h3 =>
      (show homLmjAbs (M.1 0 0) < homLmjAbs (M.1 1 1) from h3).not_le h2
  · refine eq_univ_of_forall fun M => mem_iUnion.mpr ?_
    rcases le_or_lt (homLmjAbs (M.1 1 1)) (homLmjAbs (M.1 0 0)) with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  · obtain ⟨t, ht⟩ := (hom_qhn_fiber (homQhnLift M * h) (homQhnLift (M <• h))).mp (by
      rw [hom_qhn_lift_act, op_mul, MulAction.mul_smul, hom_qhn_lift_act])
    exact ⟨t, ht.symm⟩

end Charts

/-! ### The character coordinate at one place -/

section Local

open Matrix MulOpposite
open scoped RightActions

variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K]

/-- The local character coordinate a_v(g) = −log max(|g₀₀|, |g₀₁|). -/
noncomputable def homQmlChar (g : SpecialLinearGroup (Fin 2) K) : ℝ :=
  -Real.log (homOhcMax homLmjAbs (g.1 0))

/-- The homomorphism t ↦ log |t| on K^×. -/
noncomputable def homQmlLog (K : Type*) [NontriviallyNormedField K] [ProperSpace K] :
    Kˣ →* Multiplicative ℝ where
  toFun t := Multiplicative.ofAdd (Real.log (homLmjAbs (t : K)))
  map_one' := by simp
  map_mul' s t := by
    rw [← ofAdd_add, Units.val_mul, map_mul, Real.log_mul (hom_lmj_abs_pos s.ne_zero).ne'
      (hom_lmj_abs_pos t.ne_zero).ne']

theorem hom_qml_log_apply (t : Kˣ) : (homQmlLog K t).toAdd = Real.log (homLmjAbs (t : K)) := rfl

/-- The maximum of a row of g is the absolute value of one of its entries, which is not zero. -/
theorem hom_qml_row_unit (g : SpecialLinearGroup (Fin 2) K) (i : Fin 2) :
    ∃ t : Kˣ, homLmjAbs (t : K) = homOhcMax homLmjAbs (g.1 i) := by
  have h0 : g.1 i ≠ 0 := fun h => by
    have h7 := g.2
    rw [det_fin_two] at h7
    fin_cases i <;> simp_all
  have h1 := hom_ohc_max_pos (hom_lmj_abs_nonneg (K := K)) h0
  obtain ⟨j, hj⟩ : ∃ j, homLmjAbs (g.1 i j) = homOhcMax homLmjAbs (g.1 i) := by
    rcases max_choice (homLmjAbs (g.1 i 0)) (homLmjAbs (g.1 i 1)) with h | h
    exacts [⟨0, h.symm⟩, ⟨1, h.symm⟩]
  refine ⟨Units.mk0 (g.1 i j) fun h3 => ?_, hj⟩
  rw [← hj, h3, map_zero] at h1
  exact h1.false

/-- The shift at one place: a_v(ι(t) g) = a_v(g) − log |t|. -/
theorem hom_qml_char_shift (t : Kˣ) (g : SpecialLinearGroup (Fin 2) K) :
    homQmlChar (homQohTorus K t * g) = homQmlChar g - (homQmlLog K t).toAdd := by
  have h1 : (homQohTorus K t * g).1 0 = (t : K) • g.1 0 := by
    ext j
    simp [homQohTorus, mul_apply, Fin.sum_univ_two]
  obtain ⟨s, hs⟩ := hom_qml_row_unit g 0
  rw [homQmlChar, h1, hom_ohc_max_smul hom_lmj_abs_nonneg, ← hs,
    Real.log_mul (hom_lmj_abs_pos t.ne_zero).ne' (hom_lmj_abs_pos s.ne_zero).ne', homQmlChar,
    ← hs, hom_qml_log_apply]
  ring

/-- Every a_v(g) is a value of log |·|. -/
theorem hom_qml_char_value (g : SpecialLinearGroup (Fin 2) K) :
    ∃ t, (homQmlLog K t).toAdd = homQmlChar g := by
  obtain ⟨s, hs⟩ := hom_qml_row_unit g 0
  exact ⟨s⁻¹, by rw [map_inv, toAdd_inv, hom_qml_log_apply, hs, homQmlChar]⟩

/-- **The attained pairs at one place**, over every local field K: y ∈ U(K) is arbitrary, and a is a
value of log |·| on K^×. -/
theorem hom_qml_local_pairs :
    homQmlPairs (fun g : SpecialLinearGroup (Fin 2) K => (homOhcBase K).pt <• g) homQmlChar =
      univ ×ˢ range fun t => (homQmlLog K t).toAdd :=
  hom_qml_pairs_eq (homQohTorus K) (homQmlLog K) hom_qhn_lift_act hom_qhn_fiber hom_qml_char_shift
    hom_qml_char_value

/-- At a nonarchimedean place |·| is locally constant on K^×, so it has countably many values. -/
theorem hom_qml_log_countable (hu : HomQhnUltra K) :
    (range fun t => (homQmlLog K t).toAdd).Countable := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense K
  refine (hD.image fun x => Real.log (homLmjAbs x)).mono ?_
  rintro _ ⟨t, rfl⟩
  have ht := hom_lmj_abs_pos t.ne_zero
  have h1 : ∃ c : K, c ≠ 0 ∧ homLmjAbs c < 1 := by
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
    have h2 : c ≠ 0 := norm_pos_iff.mp (one_pos.trans hc)
    exact ⟨c⁻¹, inv_ne_zero h2, by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (hom_lmj_abs_one_lt hc)⟩
  obtain ⟨c, hc0, hc⟩ := h1
  have h3 : (c * t : K) ≠ 0 := mul_ne_zero hc0 t.ne_zero
  obtain ⟨x, hx, hxD⟩ := Metric.dense_iff.mp hd (t : K) ‖(c * t : K)‖ (norm_pos_iff.mpr h3)
  have h4 : homLmjAbs ((t : K) - x) < homLmjAbs (t : K) := by
    refine (hom_lmj_abs_mono (b := c * t) ?_).trans_lt ?_
    · rw [← dist_eq_norm, dist_comm]
      exact (Metric.mem_ball.mp hx).le
    · rw [map_mul]
      exact mul_lt_of_lt_one_left ht hc
  refine ⟨x, hxD, ?_⟩
  have h5 := (hom_qhn_sub hu h4).2
  rw [sub_sub_cancel] at h5
  show Real.log (homLmjAbs x) = Real.log (homLmjAbs (t : K))
  rw [h5]

variable [MeasurableSpace K] [BorelSpace K] {O : Type*}

theorem hom_qml_char_measurable : Measurable (homQmlChar (K := K)) :=
  ((hom_lmj_abs_measurable.comp (hom_lmj_entry 0 0)).max
    (hom_lmj_abs_measurable.comp (hom_lmj_entry 0 1))).log.neg

/-- **One nonarchimedean place.** `HomMeasurableLift` is false, since only countably many a are
attained. The attained pairs form a measurable set and have measurable lifts. -/
theorem hom_qml_local_ultra [Nonempty O] (hu : HomQhnUltra K) :
    let act := fun g : SpecialLinearGroup (Fin 2) K => (homOhcBase K).pt <• g
    ¬ HomMeasurableLift (fun _ : O => act) (fun _ => homQmlChar) ∧
      HomQmlLift (fun _ : O => act) (fun _ => homQmlChar) ∧
      MeasurableSet (homQmlPairs act homQmlChar) := by
  intro act
  have hc := hom_qml_log_countable hu
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have h1 := (hom_qml_lift_iff.mp h).2 (Classical.arbitrary O)
    rw [hom_qml_local_pairs] at h1
    refine Cardinal.not_countable_real (hc.mono fun a _ => ?_)
    have h2 : (act 1, a) ∈ range act ×ˢ (univ : Set ℝ) := ⟨⟨1, rfl⟩, trivial⟩
    rw [← h1] at h2
    exact h2.2
  · exact hom_qml_lift_countable (homQohTorus K) (homQmlLog K) hom_qhn_lift_act hom_qhn_fiber
      hom_qml_char_shift hom_qhn_torus_measurable hom_qhn_lift_measurable hom_qml_char_measurable hc
  · rw [hom_qml_local_pairs]
    exact MeasurableSet.univ.prod hc.measurableSet

/-- At one place, over every local field, `HomMeasurableLift` is equivalent to the existence of a
measurable section of log |·| : K^× → ℝ. -/
theorem hom_qml_local_iff_log [Nonempty O] :
    HomMeasurableLift (fun (_ : O) (g : SpecialLinearGroup (Fin 2) K) => (homOhcBase K).pt <• g)
        (fun _ => homQmlChar) ↔
      ∃ d : ℝ → Kˣ, Measurable d ∧ ∀ b, Real.log (homLmjAbs (d b : K)) = b :=
  hom_qml_lift_iff_log (homQohTorus K) (homQmlLog K) hom_qhn_lift_act hom_qhn_fiber
    hom_qml_char_shift hom_qhn_lift_measurable hom_qml_char_measurable hom_qhn_torus_embedding

end Local

/-! ### The adelic quadric -/

section Adelic

open Matrix MulOpposite
open scoped RightActions

variable {F : Type*} [Field F] {I : Type*} {K : I → Type*} [∀ v, NontriviallyNormedField (K v)]
  [∀ v, ProperSpace (K v)] (Pl : HomOhcPlaces F K) (hPl : HomRmjModuli Pl)

/-- The character coordinate of `HomQuadricOrbitHeightInstance` at the base point z₀. -/
noncomputable abbrev homQmlCoord (g : homOhcAdelicGroup Pl) : Unit → ℝ :=
  homOhcQuadricCharacter Pl (fun _ : Unit => homOhcBase F) () g

/-- The homomorphism Log on T(𝔸), with values in the coordinate space Unit → ℝ. -/
noncomputable def homQmlAdelicLog (K : I → Type*) [∀ v, NontriviallyNormedField (K v)]
    [∀ v, ProperSpace (K v)] : homQhnIdeles K →* Multiplicative (Unit → ℝ) where
  toFun t := Multiplicative.ofAdd fun _ => (homQhnLog K t).toAdd
  map_one' := by
    rw [map_one]
    rfl
  map_mul' s t := by
    rw [map_mul]
    rfl

theorem hom_qml_adelic_log_apply (t : homQhnIdeles K) (i : Unit) :
    (homQmlAdelicLog K t).toAdd i = (homQhnLog K t).toAdd := rfl

include hPl in
/-- The character coordinate is the sum of the local ones. -/
theorem hom_qml_coord_sum (g : homOhcAdelicGroup Pl) :
    homQmlCoord Pl g () = ∑ᶠ v, homQmlChar (g.1 v) := by
  refine (hom_ohc_quadric_rows Pl g).2.trans ?_
  rw [homOhcRow, ← finsum_neg_distrib]
  refine finsum_congr fun v => ?_
  rw [hom_qhn_places_abs Pl hPl v]
  rfl

/-- At a nonarchimedean place the local coordinate of an integral matrix is zero. -/
theorem hom_qml_char_integral {k : Type*} [NontriviallyNormedField k] [ProperSpace k]
    (hu : HomQhnUltra k) {g : SpecialLinearGroup (Fin 2) k} (hg : HomOhcIntegral homLmjAbs g.1) :
    homQmlChar g = 0 := by
  have h1 := hom_ohc_max_act hu hom_lmj_abs_nonneg (Pi.single 0 1) hg
  rw [single_one_vecMul] at h1
  have h2 : homOhcMax homLmjAbs (g.1 0) = 1 := h1.trans (by simp [homOhcMax])
  rw [homQmlChar, h2, Real.log_one, neg_zero]

include hPl in
theorem hom_qml_ultra_almost : ∀ᶠ v in cofinite, HomQhnUltra (K v) := by
  filter_upwards [Pl.ultra] with v hu x y
  simpa only [hom_qhn_places_abs Pl hPl v] using hu x y

/-- The shift (13.2) at z₀ for all places Pl: a(ι(t) g) = a(g) − Log(t). -/
theorem hom_qml_coord_shift (t : homQhnIdeles K) (g : homOhcAdelicGroup Pl) :
    homQmlCoord Pl (homQhnTorusMap Pl hPl t * g) =
      homQmlCoord Pl g - (homQmlAdelicLog K t).toAdd := by
  funext i
  have h1 := (hom_ohc_quadric_torus Pl (homQhnTorusMap Pl hPl t) g
    fun v => ⟨show (homQohTorus _ (t.1 v)).1 0 1 = 0 by simp [homQohTorus],
      show (homQohTorus _ (t.1 v)).1 1 0 = 0 by simp [homQohTorus]⟩).2
  refine h1.trans ?_
  show _ = homQmlCoord Pl g () - _
  congr 1
  refine finsum_congr fun v => congrArg Real.log ?_
  rw [hom_qhn_places_abs Pl hPl v]
  rfl

include hPl in
/-- Every a(g) is a value of Log on T(𝔸). -/
theorem hom_qml_coord_value (g : homOhcAdelicGroup Pl) :
    ∃ t, (homQmlAdelicLog K t).toAdd = homQmlCoord Pl g := by
  choose t ht using fun v => hom_qml_char_value (g.1 v)
  have h1 : ∀ᶠ v in cofinite, t v ∈ homQhnUnits K v := by
    filter_upwards [hom_qml_ultra_almost Pl hPl, g.2] with v hu hg
    rw [hom_qhn_places_abs Pl hPl v] at hg
    have h2 := ht v
    rw [hom_qml_char_integral hu hg, hom_qml_log_apply] at h2
    exact Real.eq_one_of_pos_of_log_eq_zero (hom_lmj_abs_pos (t v).ne_zero) h2
  refine ⟨⟨t, h1⟩, funext fun i => ?_⟩
  show ∑ᶠ v, Real.log (homLmjAbs (t v : K v)) = homQmlCoord Pl g ()
  rw [hom_qml_coord_sum Pl hPl]
  exact finsum_congr ht

include hPl in
/-- **The attained pairs on U(𝔸)**: y ∈ U(𝔸) is arbitrary, and a is a value of Log on T(𝔸). -/
theorem hom_qml_adelic_pairs : homQmlPairs (homQhnAct Pl) (homQmlCoord Pl) =
    univ ×ˢ range fun t => (homQmlAdelicLog K t).toAdd :=
  hom_qml_pairs_eq (homQhnTorusMap Pl hPl) (homQmlAdelicLog K) (hom_qhn_section_act Pl hPl)
    (hom_qhn_adelic_fiber Pl hPl) (hom_qml_coord_shift Pl hPl) (hom_qml_coord_value Pl hPl)

/-- If every place is nonarchimedean and there are countably many places, Log has countably many
values. -/
theorem hom_qml_adelic_log_countable [Countable I] (hu : ∀ v, HomQhnUltra (K v)) :
    (range fun t => (homQmlAdelicLog K t).toAdd).Countable := by
  let B : Set ℝ := ⋃ v, range fun t => (homQmlLog (K v) t).toAdd
  have hB : B.Countable := countable_iUnion fun v => hom_qml_log_countable (hu v)
  haveI : Countable B := hB.to_subtype
  have h1 : (range (fun l : List B => (l.map Subtype.val).sum)).Countable := countable_range _
  refine (h1.image fun (b : ℝ) (_ : Unit) => b).mono ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨(homQhnLog K t).toAdd, ?_, rfl⟩
  show (∑ᶠ v, Real.log (homLmjAbs (t.1 v : K v))) ∈ _
  refine finsum_induction (fun b => b ∈ range fun l : List B => (l.map Subtype.val).sum)
    ⟨[], rfl⟩ ?_ fun v => ?_
  · rintro _ _ ⟨l, rfl⟩ ⟨m, rfl⟩
    exact ⟨l ++ m, by simp⟩
  · exact ⟨[⟨_, mem_iUnion.mpr ⟨v, t.1 v, rfl⟩⟩], by simp [hom_qml_log_apply]⟩

variable [∀ v, MeasurableSpace (K v)] [∀ v, BorelSpace (K v)] [Countable I] {O : Type*}

include hPl in
/-- The character coordinate is measurable on the restricted product: it is a finite sum on each
stage. -/
theorem hom_qml_coord_measurable : Measurable (homQmlCoord Pl) := by
  classical
  refine measurable_pi_lambda _ fun i => ?_
  have hS (v : I) : MeasurableSet (homRmjUnit Pl v) := by
    rw [hom_qhn_group_set Pl hPl v]; exact hom_qhn_group_integral_measurable
  have hf : {v | ¬ HomQhnUltra (K v)}.Finite := hom_qml_ultra_almost Pl hPl
  refine hom_qhn_glue (S := homRmjUnit Pl) hS hf.toFinset (J := fun g => homQmlCoord Pl g i)
    (j := fun T g => ∑ v ∈ T, homQmlChar (g.1 v))
    (fun T => Finset.measurable_sum _ fun v _ => hom_qml_char_measurable.comp
      ((measurable_pi_apply v).comp measurable_subtype_coe)) fun T hT g hg => ?_
  refine (hom_qml_coord_sum Pl hPl g).trans (finsum_eq_sum_of_support_subset _ fun v hv => ?_)
  by_contra h2
  have hu : HomQhnUltra (K v) := by
    by_contra h3
    exact h2 (hT (hf.mem_toFinset.mpr h3))
  have h3 : g.1 v ∈ homRmjUnit Pl v := hg v h2
  rw [hom_qhn_group_set Pl hPl v] at h3
  exact hv (hom_qml_char_integral hu h3)

include hPl in
/-- On U(𝔸) the original interface is equivalent to the existence of a measurable section of Log. -/
theorem hom_qml_adelic_iff_log [Nonempty O] :
    HomMeasurableLift (fun _ : O => homQhnAct Pl) (fun _ => homQmlCoord Pl) ↔
      ∃ d : (Unit → ℝ) → homQhnIdeles K, Measurable d ∧
        ∀ b, (homQmlAdelicLog K (d b)).toAdd = b := by
  haveI := hom_rhd_subgroup_mul (homOhcAdelicGroup Pl)
  exact hom_qml_lift_iff_log (homQhnTorusMap Pl hPl) (homQmlAdelicLog K)
    (hom_qhn_section_act Pl hPl) (hom_qhn_adelic_fiber Pl hPl) (hom_qml_coord_shift Pl hPl)
    (hom_qhn_section_measurable Pl hPl) (hom_qml_coord_measurable Pl hPl)
    (hom_qhn_torus_map_embedding Pl hPl)

include hPl in
/-- **Without archimedean places the interface is false, also adelically.** The attained pairs form
a measurable set and have measurable lifts. This case does not occur for a number field. -/
theorem hom_qml_adelic_ultra [Nonempty O] (hu : ∀ v, HomQhnUltra (K v)) :
    ¬ HomMeasurableLift (fun _ : O => homQhnAct Pl) (fun _ => homQmlCoord Pl) ∧
      HomQmlLift (fun _ : O => homQhnAct Pl) (fun _ => homQmlCoord Pl) ∧
      MeasurableSet (homQmlPairs (homQhnAct Pl) (homQmlCoord Pl)) := by
  haveI := hom_rhd_subgroup_mul (homOhcAdelicGroup Pl)
  have hc := hom_qml_adelic_log_countable hu
  refine ⟨fun h => ?_, ?_, ?_⟩
  · obtain ⟨d, -, hd⟩ := (hom_qml_adelic_iff_log Pl hPl).mp h
    refine Cardinal.not_countable_real ((hc.image fun f => f ()).mono fun a _ => ?_)
    exact ⟨fun _ => a, ⟨d fun _ => a, hd _⟩, rfl⟩
  · exact hom_qml_lift_countable (homQhnTorusMap Pl hPl) (homQmlAdelicLog K)
      (hom_qhn_section_act Pl hPl) (hom_qhn_adelic_fiber Pl hPl) (hom_qml_coord_shift Pl hPl)
      (hom_qhn_torus_map_measurable Pl hPl) (hom_qhn_section_measurable Pl hPl)
      (hom_qml_coord_measurable Pl hPl) hc
  · rw [hom_qml_adelic_pairs Pl hPl]
    exact MeasurableSet.univ.prod hc.measurableSet

end Adelic

/-! ### Number fields -/

section NumberField

open NumberField IsDedekindDomain Matrix MulOpposite
open scoped RightActions

variable (F : Type*) [Field F] [NumberField F]

local notation "Pl" => homOhcNumberField F

/-- At a finite place the values of log |·| are the integral multiples of log N(w). -/
theorem hom_qml_finite_values (w : HeightOneSpectrum (𝓞 F)) :
    (range fun t => (homQmlLog (HomOhcCompletion F (.inr w)) t).toAdd) =
      range fun m : ℤ => m * Real.log (Ideal.absNorm w.asIdeal) := by
  obtain ⟨π, hπ0, -, hv⟩ := place_uniformizer_valuation w
  have hπ := place_uniformizer_norm w hv
  have hπ0' : (π : w.adicCompletion F) ≠ 0 := fun h => hπ0 (Subtype.ext h)
  have h1 (x : w.adicCompletion F) :
      homLmjAbs (K := HomOhcCompletion F (.inr w)) x = ‖x‖ :=
    (hom_rmj_abs_number_field F (.inr w) x).symm
  have h2 (n : ℤ) : Real.log ‖(π : w.adicCompletion F) ^ n‖ =
      (-n : ℤ) * Real.log (Ideal.absNorm w.asIdeal) := by
    rw [norm_zpow, hπ, Real.log_zpow, Real.log_inv]
    push_cast
    ring
  ext a
  constructor
  · rintro ⟨t, rfl⟩
    let x : w.adicCompletion F := (t : HomOhcCompletion F (.inr w))
    have hx : x ≠ 0 := t.ne_zero
    obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff Valued.v).mpr hx)
    have h3 : ‖x‖ = ‖(π : w.adicCompletion F) ^ (-n.toAdd)‖ := by
      have h5 : Valued.v ((π : w.adicCompletion F) ^ (-n.toAdd)) = Valued.v x := by
        rw [map_zpow₀, hv, ← hn, ← WithZero.coe_zpow, ← ofAdd_zsmul]
        congr 1
        simp
      show ((Valuation.RankOne.hom _ (Valued.v x) : ℝ≥0) : ℝ) =
        ((Valuation.RankOne.hom _ (Valued.v _) : ℝ≥0) : ℝ)
      rw [h5]
    refine ⟨n.toAdd, ?_⟩
    show _ = Real.log (homLmjAbs (K := HomOhcCompletion F (.inr w)) x)
    rw [h1, h3, h2, neg_neg]
  · rintro ⟨m, rfl⟩
    let t : (HomOhcCompletion F (.inr w))ˣ :=
      Units.mk0 ((π : w.adicCompletion F) ^ (-m)) (zpow_ne_zero _ hπ0')
    refine ⟨t, ?_⟩
    show Real.log (homLmjAbs (K := HomOhcCompletion F (.inr w))
      ((π : w.adicCompletion F) ^ (-m))) = _
    rw [h1, h2, neg_neg]

variable [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

/-- At an infinite place log |·| has a measurable section on ℝ. It is the local factor of
`hom_qhn_scaling`, whose statement does not contain it. -/
theorem hom_qml_arch_scale (w : InfinitePlace F) :
    ∃ d : ℝ → (HomOhcCompletion F (.inl w))ˣ, Measurable d ∧
      ∀ b, Real.log (homLmjAbs (d b : HomOhcCompletion F (.inl w))) = b := by
  obtain ⟨j, hj, hjn⟩ : ∃ j : ℝ →+* HomOhcCompletion F (.inl w),
      Continuous j ∧ ∀ r, ‖j r‖ = |r| := by
    by_cases h : w.IsReal
    · let e := homQhnReal F w h
      have h1 : Isometry (e.symm : ℝ → HomOhcCompletion F (.inl w)) :=
        (hom_qhn_real_isometry F w h).right_inv e.apply_symm_apply
      refine ⟨(e.symm : ℝ →+* HomOhcCompletion F (.inl w)), h1.continuous, fun r => ?_⟩
      have h2 := h1.dist_eq r 0
      rwa [dist_zero_right, Real.norm_eq_abs, map_zero, dist_zero_right] at h2
    · let e := homQhnComplex F w (InfinitePlace.not_isReal_iff_isComplex.mp h)
      have h1 : Isometry (e.symm : ℂ → HomOhcCompletion F (.inl w)) :=
        (hom_qhn_complex_isometry F w _).right_inv e.apply_symm_apply
      refine ⟨(e.symm : ℂ →+* HomOhcCompletion F (.inl w)).comp Complex.ofRealHom,
        h1.continuous.comp Complex.continuous_ofReal, fun r => ?_⟩
      have h2 := h1.dist_eq (r : ℂ) 0
      rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, map_zero, dist_zero_right] at h2
  have hn : (w.mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr InfinitePlace.mult_ne_zero
  refine ⟨fun a => Units.mk0 (j (Real.exp (a / w.mult)))
    ((map_ne_zero j).mpr (Real.exp_pos _).ne'), ?_, fun a => ?_⟩
  · exact (hom_qhn_units_embedding (K := HomOhcCompletion F (.inl w))).measurable_comp_iff.mp
      (hj.measurable.comp (Real.measurable_exp.comp (measurable_id.div_const _)))
  · rw [Units.val_mk0, ← hom_rmj_abs_number_field]
    show Real.log (‖j (Real.exp (a / w.mult))‖ ^ w.mult) = a
    rw [hjn, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul, mul_div_cancel₀ _ hn, Real.log_exp]

/-- **One place of a number field.** For the orbit map and the local character coordinate at v:

1. `HomMeasurableLift` holds if and only if v is infinite;
2. the attained pairs have measurable lifts and form a measurable set, at every v;
3. at a finite place w the attained pairs are the (y, m log N(w)) with m ∈ ℤ. In particular
   (y, log N(w) / 2) has no lift, for any y. -/
theorem hom_qml_number_field_local {O : Type*} [Nonempty O] :
    let act := fun v (g : SpecialLinearGroup (Fin 2) (HomOhcCompletion F v)) =>
      (homOhcBase (HomOhcCompletion F v)).pt <• g
    (∀ v, HomMeasurableLift (fun _ : O => act v) (fun _ => homQmlChar) ↔ ∃ w, v = Sum.inl w) ∧
    (∀ v, HomQmlLift (fun _ : O => act v) (fun _ => homQmlChar) ∧
      MeasurableSet (homQmlPairs (act v) homQmlChar)) ∧
    ∀ w : HeightOneSpectrum (𝓞 F), homQmlPairs (act (.inr w)) homQmlChar =
        univ ×ˢ (range fun m : ℤ => m * Real.log (Ideal.absNorm w.asIdeal)) ∧
      ∀ y, (y, Real.log (Ideal.absNorm w.asIdeal) / 2) ∉ homQmlPairs (act (.inr w)) homQmlChar := by
  intro act
  have h1 (w : InfinitePlace F) :
      HomMeasurableLift (fun _ : O => act (.inl w)) (fun _ => homQmlChar) :=
    hom_qml_local_iff_log.mpr (hom_qml_arch_scale F w)
  refine ⟨fun v => ⟨fun h => ?_, ?_⟩, fun v => ?_, fun w => ?_⟩
  · rcases v with w | w
    · exact ⟨w, rfl⟩
    · exact absurd h (hom_qml_local_ultra (hom_qhn_finite_ultra F w)).1
  · rintro ⟨w, rfl⟩
    exact h1 w
  · rcases v with w | w
    · refine ⟨(hom_qml_lift_iff.mp (h1 w)).1, hom_qml_pairs_measurable (fun _ => ?_) (h1 w)
        (Classical.arbitrary O)⟩
      have h2 : range (act (.inl w)) = univ :=
        eq_univ_of_forall fun y => ⟨homQhnLift y, hom_qhn_lift_act y⟩
      rw [h2]
      exact MeasurableSet.univ
    · exact (hom_qml_local_ultra (O := O) (hom_qhn_finite_ultra F w)).2
  · have h2 := hom_qml_local_pairs (K := HomOhcCompletion F (.inr w))
    rw [hom_qml_finite_values] at h2
    refine ⟨h2, fun y hy => ?_⟩
    have h3 : (y, Real.log (Ideal.absNorm w.asIdeal) / 2) ∈
      univ ×ˢ (range fun m : ℤ => m * Real.log (Ideal.absNorm w.asIdeal)) := h2 ▸ hy
    obtain ⟨-, m, hm⟩ := h3
    have hq : 0 < Real.log (Ideal.absNorm w.asIdeal) := Real.log_pos (by
      exact_mod_cast RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w)
    have h4 : (m : ℝ) * Real.log (Ideal.absNorm w.asIdeal) =
      Real.log (Ideal.absNorm w.asIdeal) / 2 := hm
    have h5 : (2 * m : ℝ) = 1 := by
      refine mul_right_cancel₀ hq.ne' ?_
      linear_combination 2 * h4
    have h6 : 2 * m = 1 := by exact_mod_cast h5
    omega

/-- **The explicit measurable lift on U(𝔸) × ℝ over a number field.** There is a measurable
homomorphism d with Log(d(b)) = b, with values in the ideles. With the section σ of the orbit map,
the map (y, a) ↦ ι(d(a(σ(y)) − a)) σ(y) is measurable, and it is a lift of every pair (y, a). -/
theorem hom_qml_adelic_lift :
    ∃ d : ℝ → homQhnIdeles (HomOhcCompletion F), Measurable d ∧ (∀ b c, d (b + c) = d b * d c) ∧
      let τ := homQmlMap (homQhnTorusMap Pl (hom_rmj_abs_number_field F)) (homQmlCoord Pl)
        (homQhnSection Pl (hom_rmj_abs_number_field F)) fun b => d (b ())
      Measurable τ ∧ ∀ y a, homQhnAct Pl (τ (y, a)) = y ∧ homQmlCoord Pl (τ (y, a)) = a := by
  haveI := hom_rhd_subgroup_mul (homOhcAdelicGroup Pl)
  have hPl := hom_rmj_abs_number_field F
  obtain ⟨d, hd, hL, hda⟩ := hom_qhn_scaling F
  refine ⟨d, hd, hda, ?_, fun y a => ?_⟩
  · have h1 : Measurable fun w : HomOhcAdelicQuadric Pl × (Unit → ℝ) =>
        homQhnSection Pl hPl w.1 := (hom_qhn_section_measurable Pl hPl).comp measurable_fst
    exact ((hom_qhn_torus_map_measurable Pl hPl).comp (hd.comp ((measurable_pi_apply ()).comp
      (((hom_qml_coord_measurable Pl hPl).comp h1).sub measurable_snd)))).mul h1
  · refine hom_qml_map_lift (homQhnTorusMap Pl hPl) (homQmlAdelicLog (HomOhcCompletion F))
      (hom_qhn_section_act Pl hPl) (hom_qhn_adelic_fiber Pl hPl) (hom_qml_coord_shift Pl hPl) y a ?_
    funext i
    rw [hom_qml_adelic_log_apply, hL]
    rfl

/-- **The interface `HomMeasurableLift` holds for U = T\SL₂ over a number field.** The data are
those of `hom_ohc_quadric_match`: any family O of rational points z, each with a nonzero rational
vector on its line, the orbit maps g ↦ z·g with values in U(𝔸), and the character coordinates
a_z. Each orbit is all of U(𝔸), and every pair (y, a) has a lift. There is no hypothesis. -/
theorem hom_qml_number_field {O : Type*} (w : O → HomOhcLine F) :
    HomMeasurableLift (fun z (g : homOhcAdelicGroup Pl) => homQohDiag Pl (w z).pt <• g)
        (homOhcQuadricCharacter Pl w) ∧
      ∀ z, range (fun g : homOhcAdelicGroup Pl => homQohDiag Pl (w z).pt <• g) = univ ∧
        homQmlPairs (fun g : homOhcAdelicGroup Pl => homQohDiag Pl (w z).pt <• g)
          (homOhcQuadricCharacter Pl w z) = univ := by
  haveI := hom_rhd_subgroup_mul (homOhcAdelicGroup Pl)
  obtain ⟨d, -, -, hm, hl⟩ := hom_qml_adelic_lift F
  choose γ hγ using fun z => hom_qoh_transitive (w z).pt
  have h1 (z : O) (g : homOhcAdelicGroup Pl) : homQohDiag Pl (w z).pt <• g =
      homQhnAct Pl (homOhcRational Pl (γ z) * g) := by
    rw [← hγ z, homQhnAct, op_mul, MulAction.mul_smul]
    exact congrArg (fun y => y <• g) (hom_ohc_diag (homOhcQuadricAdelic Pl) _ (γ z))
  have h2 (z : O) (g : homOhcAdelicGroup Pl) : homOhcQuadricCharacter Pl w z g =
      homQmlCoord Pl (homOhcRational Pl (γ z) * g) := by
    funext i
    have h3 := hom_ohc_log_act (homOhcLineBundle Pl) (homOhcBase F) (γ z) g
    have h4 := hom_ohc_log_fiber (homOhcLineBundle Pl) (e := homOhcBase F <• γ z) (e' := w z)
      (hγ z) g
    exact h4.trans h3
  have h3 : homQmlPairs (homQhnAct Pl) (homQmlCoord Pl) = univ :=
    eq_univ_of_forall fun q => ⟨_, Prod.ext (hl q.1 q.2).1 (hl q.1 q.2).2⟩
  obtain ⟨h4, h5⟩ := hom_qml_translate (fun z => homOhcRational Pl (γ z)) h1 h2
  have h6 (z : O) := (h4 z).trans h3
  have h7 (z : O) : range (fun g : homOhcAdelicGroup Pl => homQohDiag Pl (w z).pt <• g) = univ :=
    eq_univ_of_forall fun y => by
      obtain ⟨g, hg⟩ : (y, (0 : Unit → ℝ)) ∈ homQmlPairs
        (fun g : homOhcAdelicGroup Pl => homQohDiag Pl (w z).pt <• g)
          (homOhcQuadricCharacter Pl w z) := h6 z ▸ trivial
      exact ⟨g, congrArg Prod.fst hg⟩
  refine ⟨hom_qml_lift_iff.mpr ⟨h5 fun _ => ⟨_, hm, fun q _ => hl q.1 q.2⟩, fun z => ?_⟩,
    fun z => ⟨h7 z, h6 z⟩⟩
  rw [h6 z, h7 z, univ_prod_univ]

/-- **The measurable section U(𝔸) → SL₂(𝔸) over a number field**, for the σ-algebras of the
components. It is σ_v at every place v. At every finite place it maps integral points to integral
matrices, with no exceptions, so its values are in the restricted product. -/
theorem hom_qml_adelic_section :
    let σ := homQhnSection Pl (hom_rmj_abs_number_field F)
    Measurable σ ∧ (∀ y, homQhnAct Pl (σ y) = y) ∧ (∀ y v, (σ y).1 v = homQhnLift (y.1 v)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 F)) y, y.1 (.inr w) ∈ homRmjIntegral Pl (.inr w) →
        (σ y).1 (.inr w) ∈ homRmjUnit Pl (.inr w) := by
  have hPl := hom_rmj_abs_number_field F
  refine ⟨hom_qhn_section_measurable Pl hPl, hom_qhn_section_act Pl hPl, fun _ _ => rfl,
    fun w y hy => ?_⟩
  rw [hom_rmj_integral_set Pl hPl] at hy
  rw [hom_qhn_group_set Pl hPl]
  exact hom_qhn_lift_integral (hom_qhn_finite_ultra F w) hy

/-- **Joint measurability of the periods on U(𝔸) × ℝ** (ℝ is written as Unit → ℝ). For every period model over the orbit maps
and character coordinates of `hom_qml_number_field`, the period 𝒫_z(Ψ; y, a) is measurable
in (y, a). The lifts and the measurability of the orbits are proved. The period model D and
the projection p are data. -/
theorem hom_qml_number_field_period {O : Type*} (w : O → HomOhcLine F) {X : Type*}
    {H Q : O → Type*} [∀ z, Group (H z)] [∀ z, MeasurableSpace (Q z)]
    {p : homOhcAdelicGroup Pl → X} (D : HomPeriodModel
      (fun z (g : homOhcAdelicGroup Pl) => homQohDiag Pl (w z).pt <• g)
      (homOhcQuadricCharacter Pl w) p H Q)
    [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (hp : Measurable p) {Ψ : X → E} (hΨ : Measurable Ψ)
    (z : O) : Measurable (Function.uncurry (D.period Ψ z)) := by
  haveI := hom_rhd_subgroup_mul (homOhcAdelicGroup Pl)
  obtain ⟨h1, h2⟩ := hom_qml_number_field F w
  refine hom_model_measurable D (fun z => ?_) h1 hp hΨ z
  rw [(h2 z).1]
  exact MeasurableSet.univ

end NumberField

end Manin
