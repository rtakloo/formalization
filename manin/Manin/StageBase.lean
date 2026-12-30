import Manin.CylinderApplication
import Manin.DenseLimits
import Manin.ProductDensity
import Manin.BoundaryFunctional

/-! Proposition 6.1, Step 1. Transitivity gives the base of the induction.
The scalar test at one controls the masses along the filter. This permits
uniform approximation in the product variable at every later stage. -/

namespace Manin

open MeasureTheory Filter Topology

variable {ι J D X H : Type*} {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace D]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    {π : Measure X} {x : D → X} {y : D → (∀ v, Y v)}
    {ν : J → Measure D} {l : Filter J} {c : ℝ} {R : H → X → X}

/-- The scalar convergence assumption (1) of Proposition 6.1. -/
def ScalarStageTests (y : D → (∀ v, Y v)) (ν : J → Measure D) (l : Filter J) (c : ℝ) : Prop :=
  ∀ (h : (∀ v, Y v) → ℂ) (B : Finset ι), Continuous h → DependsOn h (↑B : Set ι) →
    Tendsto (fun i => ∫ d, h (y d) ∂ν i) l
      (𝓝 ((c : ℂ) * (∫ a, h a ∂Measure.infinitePi m)))

/-- At the base stage every invariant test on the quotient is constant. -/
theorem lower_stage_of_scalar [IsProbabilityMeasure π]
    (htrans : ∀ w z, ∃ g, R g w = z) (hs : ScalarStageTests m y ν l c) :
    LowerStageTests m π x y ν l c R := by
  intro K h B _ hinv hh hdep
  obtain ⟨w,_⟩ := nonempty_of_measure_ne_zero (μ := π) (s := Set.univ) (by simp)
  have he : K = fun _ => K w := by
    funext z
    obtain ⟨g,rfl⟩ := htrans w z
    exact hinv g w
  rw [he]
  have hπ : π.real Set.univ = 1 := by simp
  simp only [integral_const_mul, integral_const, hπ, one_smul]
  rw [mul_comm (c : ℂ) (K w), mul_assoc]
  exact (hs h B hh hdep).const_mul (K w)

/-- A one-point quotient recovers the mass limit directly from scalar tests. -/
theorem tendsto_mass_of_scalar_stage (hs : ScalarStageTests m y ν l c) :
    Tendsto (fun i => (ν i).real Set.univ) l (𝓝 c) := by
  exact tendsto_mass_of_lower_stage m (π := Measure.dirac ()) (x := fun _ => ())
    (R := fun _ : Unit => id) (lower_stage_of_scalar m (fun _ _ => ⟨(), Subsingleton.elim _ _⟩) hs)

/-- An eventual operator norm bound suffices to pass to the closed span,
which need not be the whole ambient space. -/
theorem tendsto_of_eventually_bounded_test_closure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {L : J → E →L[ℂ] ℂ} {P : E →L[ℂ] ℂ}
    {S : Set E} {M : ℝ} (hM : 0 ≤ M) (hb : ∀ᶠ i in l, ‖L i‖ ≤ M)
    (ht : ∀ f ∈ S, Tendsto (fun i => L i f) l (𝓝 (P f)))
    {f : E} (hf : f ∈ closure (Submodule.span ℂ S : Set E)) :
    Tendsto (fun i => L i f) l (𝓝 (P f)) := by
  refine tendsto_of_uniform_approximation hM (norm_nonneg P) fun δ hδ => ?_
  obtain ⟨g,hg,hdist⟩ := Metric.mem_closure_iff.mp hf δ hδ
  rw [dist_eq_norm] at hdist
  let u := fun i => if ‖L i‖ ≤ M then L i g else L i f
  have hu : Tendsto u l (𝓝 (P g)) :=
    (tendsto_on_test_span ht hg).congr' (hb.mono fun i hi => by simp only [u, if_pos hi])
  refine ⟨u, P g, hu, fun i => ?_, ?_⟩
  · unfold u
    split
    · rename_i hi
      rw [← map_sub, mul_comm δ]
      exact ((L i).le_opNorm _).trans (mul_le_mul hi hdist.le (norm_nonneg _) hM)
    · rw [sub_self, norm_zero]
      exact mul_nonneg hδ.le hM
  · rw [← map_sub, mul_comm δ]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _))

section Functionals

variable {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    [CompactSpace X] [OpensMeasurableSpace X] [CompactSpace W] [OpensMeasurableSpace W] {a : D → W}

/-- The norm bound uses the mass of the individual sampling measure. -/
theorem exists_stage_functionals (ν : J → Measure D) [∀ i, IsFiniteMeasure (ν i)]
    (hx : Measurable x) (hy : Measurable a) (K : C(X, ℂ)) :
    ∃ L : J → (C(W, ℂ) →L[ℂ] ℂ),
      (∀ i, ‖L i‖ ≤ ‖K‖ * (ν i).real Set.univ) ∧
      ∀ i h, L i h = ∫ d, K (x d) * h (a d) ∂ν i := by
  have hi (i : J) (h : C(W, ℂ)) :
      Integrable (fun d => K (x d) * h (a d)) (ν i) :=
    integrable_cylinder_product (ν i) hx hy K.continuous h.continuous h.continuous.measurable
  let T (i : J) : C(W, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun h => ∫ d, K (x d) * h (a d) ∂ν i
      map_add' := by
        intro h g
        simp only [ContinuousMap.add_apply, mul_add, integral_add (hi i h) (hi i g)]
      map_smul' := by
        intro z h
        change (∫ d, K (x d) * (z * h (a d)) ∂ν i) = z * ∫ d, K (x d) * h (a d) ∂ν i
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun _ => mul_left_comm _ _ _) }
  have hT (i : J) (h : C(W, ℂ)) : ‖T i h‖ ≤ ‖K‖ * (ν i).real Set.univ * ‖h‖ := by
    rw [mul_right_comm]
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun d => ?_)
    rw [norm_mul]
    exact mul_le_mul (K.norm_coe_le_norm _) (h.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  exact ⟨fun i => (T i).mkContinuous _ (hT i),
    fun i => (T i).mkContinuous_norm_le (mul_nonneg (norm_nonneg _) measureReal_nonneg) (hT i),
    fun _ _ => rfl⟩

/-- Uniform approximation of the second factor from any family of continuous tests. -/
theorem stage_limit_of_mem_closure_span [∀ i, IsFiniteMeasure (ν i)]
    {σ : Measure W} [IsFiniteMeasure σ] (hx : Measurable x) (ha : Measurable a)
    (hc : Tendsto (fun i => (ν i).real Set.univ) l (𝓝 c)) (K : C(X, ℂ))
    {C : ℂ} {S : Set C(W, ℂ)} (ht : ∀ g ∈ S,
      Tendsto (fun i => ∫ d, K (x d) * g (a d) ∂ν i) l (𝓝 (C * ∫ w, g w ∂σ)))
    {h : C(W, ℂ)} (hh : h ∈ closure (Submodule.span ℂ S : Set C(W, ℂ))) :
    Tendsto (fun i => ∫ d, K (x d) * h (a d) ∂ν i) l (𝓝 (C * ∫ w, h w ∂σ)) := by
  obtain ⟨L,hb,hL⟩ := exists_stage_functionals ν hx ha K
  let M := ‖K‖ * (|c| + 1)
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg _) (add_nonneg (abs_nonneg _) zero_le_one)
  have hbound : ∀ᶠ i in l, ‖L i‖ ≤ M := by
    have hlt : c < |c| + 1 := (le_abs_self _).trans_lt (lt_add_one _)
    filter_upwards [hc.eventually (gt_mem_nhds hlt)] with i hi
    exact (hb i).trans (mul_le_mul_of_nonneg_left hi.le (norm_nonneg _))
  let P := untwistedBoundaryFunctional σ C
  have he (g : C(W, ℂ)) : P g = C * ∫ w, g w ∂σ := by
    rw [show P = untwistedBoundaryFunctional σ C from rfl, untwistedBoundaryFunctional_apply, mul_comm]
  have htest (g) (hg : g ∈ S) : Tendsto (fun i => L i g) l (𝓝 (P g)) := by
    simp only [hL, he]
    exact ht g hg
  simpa only [hL, he] using tendsto_of_eventually_bounded_test_closure hM hbound htest hh

end Functionals

variable [CompactSpace X] [OpensMeasurableSpace X] [∀ v, CompactSpace (Y v)]
    [OpensMeasurableSpace (∀ v, Y v)] [∀ i, IsFiniteMeasure (ν i)]

/-- The closed span of a family of quotient tests can be used at a fixed
continuous test of the place coordinates. -/
theorem stage_quotient_closure [IsFiniteMeasure π] (hx : Measurable x) (hy : Measurable y)
    (hc : Tendsto (fun i => (ν i).real Set.univ) l (𝓝 c)) {h : (∀ v, Y v) → ℂ}
    (hh : Continuous h) {S : Set C(X, ℂ)}
    (ht : ∀ g ∈ S, Tendsto (fun i => ∫ d, g (x d) * h (y d) ∂ν i) l
      (𝓝 ((c : ℂ) * (∫ w, g w ∂π) * (∫ a, h a ∂Measure.infinitePi m))))
    {K : C(X, ℂ)} (hK : K ∈ closure (Submodule.span ℂ S : Set C(X, ℂ))) :
    Tendsto (fun i => ∫ d, K (x d) * h (y d) ∂ν i) l
      (𝓝 ((c : ℂ) * (∫ w, K w ∂π) * (∫ a, h a ∂Measure.infinitePi m))) := by
  let coeff := (c : ℂ) * (∫ a, h a ∂Measure.infinitePi m)
  have he (g : C(X, ℂ)) : Tendsto (fun i => ∫ d, h (y d) * g (x d) ∂ν i) l
      (𝓝 (coeff * ∫ w, g w ∂π)) ↔
      Tendsto (fun i => ∫ d, g (x d) * h (y d) ∂ν i) l
        (𝓝 ((c : ℂ) * (∫ w, g w ∂π) * (∫ a, h a ∂Measure.infinitePi m))) := by
    unfold coeff
    rw [mul_right_comm (c : ℂ)]
    simp_rw [mul_comm (h _)]
  exact (he K).mp (stage_limit_of_mem_closure_span hy hx hc ⟨h,hh⟩
    (fun g hg => (he g).mpr (ht g hg)) hK)

/-- Uniform approximation in the second variable does not change the
invariance required of the first variable. -/
theorem lower_stage_all_continuous [∀ v, T2Space (Y v)] [IsProbabilityMeasure π]
    (hx : Measurable x) (hy : Measurable y) (ht : LowerStageTests m π x y ν l c R)
    {K : X → ℂ} {h : (∀ v, Y v) → ℂ}
    (hK : Continuous K) (hinv : ∀ g w, K (R g w) = K w) (hh : Continuous h) :
    Tendsto (fun i => ∫ d, K (x d) * h (y d) ∂ν i) l
      (𝓝 ((c : ℂ) * (∫ w, K w ∂π) * (∫ a, h a ∂Measure.infinitePi m))) := by
  let p : ∀ v, C((∀ i, Y i), Y v) := fun v => ⟨fun a => a v, continuous_apply v⟩
  have hp : ∀ a b, a ≠ b → ∃ v, p v a ≠ p v b := by
    intro a b hab
    by_contra! he
    exact hab (funext he)
  refine stage_limit_of_mem_closure_span hx hy (tendsto_mass_of_lower_stage m ht) ⟨K,hK⟩
    (h := ⟨h,hh⟩) ?_ (dense_span_coordinateProducts p hp _)
  intro g hg
  obtain ⟨S,f,hf⟩ := hg
  have hd : DependsOn (fun a => g a) (↑S : Set ι) := by
    intro a b hab
    change g a = g b
    rw [hf, hf]
    exact Finset.prod_congr rfl fun v hv => congrArg (f v) (hab v hv)
  exact ht K g S hK hinv g.continuous hd

end Manin
