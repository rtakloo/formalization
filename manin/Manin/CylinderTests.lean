import Manin.CentralMean
import Manin.CylinderVanishing

/-! §6.1, Step 3. The lower stage applies to continuous invariant tests
on the quotient, paired with continuous tests of finitely many places.
The latter tests can include the indicator of a clopen cylinder. -/

namespace Manin

open MeasureTheory Filter Topology

variable {ι J D X H : Type*} {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace D]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    {π : Measure X} {x : D → X} {y : D → (∀ v, Y v)}
    {ν : J → Measure D} {l : Filter J} {c : ℝ} {A : H → X → X}

/-- The lower stage is stated for all continuous invariant tests, independently
of the partition and the particular eigenfunctions to be squared. -/
def LowerStageTests (π : Measure X) (x : D → X) (y : D → (∀ v, Y v))
    (ν : J → Measure D) (l : Filter J) (c : ℝ) (A : H → X → X) : Prop :=
  ∀ (K : X → ℂ) (h : (∀ v, Y v) → ℂ) (B : Finset ι), Continuous K →
    (∀ g w, K (A g w) = K w) → Continuous h → DependsOn h (↑B : Set ι) →
    Tendsto (fun i => ∫ d, K (x d) * h (y d) ∂ν i) l
      (𝓝 ((c : ℂ) * (∫ w, K w ∂π) * (∫ a, h a ∂Measure.infinitePi m)))

theorem lower_stage_real (ht : LowerStageTests m π x y ν l c A)
    {K : X → ℝ} {h : (∀ v, Y v) → ℝ} {B : Finset ι}
    (hK : Continuous K) (hinv : ∀ g w, K (A g w) = K w)
    (hh : Continuous h) (hdep : DependsOn h (↑B : Set ι)) :
    Tendsto (fun i => ∫ d, K (x d) * h (y d) ∂ν i) l
      (𝓝 (c * (∫ w, K w ∂π) * (∫ a, h a ∂Measure.infinitePi m))) := by
  have hc := ht (fun w => (K w : ℂ)) (fun a => (h a : ℂ)) B
    (Complex.continuous_ofReal.comp hK) (fun g w => congrArg Complex.ofReal (hinv g w))
    (Complex.continuous_ofReal.comp hh) (fun _ _ he => congrArg Complex.ofReal (hdep he))
  apply Filter.tendsto_ofReal_iff.mp
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal] using hc

variable {φ : (∀ v, Y v) → ℂ} {χ : H → ℂ} {B S : Finset ι}

theorem lower_stage_cylinder_square (ht : LowerStageTests m π x y ν l c A)
    {U : Set (∀ v, Y v)} {K : X → ℂ}
    (hφ : Continuous φ) (hdep : DependsOn φ (↑B : Set ι))
    (hU : IsClopen U) (hm : MeasurableSet U)
    (hfin : DependsOn (fun a => a ∈ U) (↑S : Set ι))
    (hK : Continuous K) (hχ : ∀ g, ‖χ g‖ = 1)
    (he : ∀ g w, K (A g w) = χ g * K w) :
    Tendsto (fun i => ∫ d, ‖K (x d)‖ ^ 2 * U.indicator (fun a => ‖φ a‖ ^ 2) (y d) ∂ν i) l
      (𝓝 (c * (∫ w, ‖K w‖ ^ 2 ∂π) * (∫ a in U, ‖φ a‖ ^ 2 ∂Measure.infinitePi m))) := by
  classical
  obtain ⟨hk,hi⟩ := continuous_central_square hK hχ he
  rw [← integral_indicator hm]
  exact lower_stage_real m ht hk hi (continuous_cylinder_square hU hφ)
    (dependsOn_cylinder_square hfin hdep)

/-- Compactness bounds the pulled-back integrand, with no topological
conditions on the sampling space or continuity of the sampling maps. -/
theorem integrable_cylinder_product {W R : Type*} [TopologicalSpace W] [MeasurableSpace W]
    [CompactSpace W] [CompactSpace X] [OpensMeasurableSpace X]
    [RCLike R] [MeasurableSpace R] [BorelSpace R] {ξ : D → W} {K : X → R} {h : W → R}
    (σ : Measure D) [IsFiniteMeasure σ] (hx : Measurable x) (hξ : Measurable ξ)
    (hK : Continuous K) (hh : Continuous h) (hm : Measurable h) :
    Integrable (fun d => K (x d) * h (ξ d)) σ := by
  have hc : Continuous (fun z : X × W => K z.1 * h z.2) :=
    (hK.comp continuous_fst).mul (hh.comp continuous_snd)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (integrable_const C).mono'
    ((hK.measurable.comp hx).mul (hm.comp hξ)).aestronglyMeasurable
    (Eventually.of_forall fun d => hC (x d, ξ d) (Set.mem_univ _))

variable [CompactSpace X] [OpensMeasurableSpace X] [∀ v, CompactSpace (Y v)]
    [∀ i, IsFiniteMeasure (ν i)] {n : ℕ} {U : Fin n → Set (∀ v, Y v)}
    {G : Fin n → X → ℂ} {F : D → ℂ} {b : (∀ v, Y v) → ℝ} {z : J → ℂ}

/-- Measurability is required only of the specific clopen cylinders and test,
so the full product need not carry its Borel sigma-algebra. -/
theorem cylinderInduction_of_measurable_lower_stage (hx : Measurable x) (hy : Measurable y)
    (hφ : Continuous φ) (hφm : Measurable φ) (hdep : DependsOn φ (↑B : Set ι))
    (hpart : ∀ a, ∃! j, a ∈ U j) (hU : ∀ j, IsClopen (U j))
    (hm : ∀ j, MeasurableSet (U j))
    (hfin : ∀ j, DependsOn (fun a => a ∈ U j) (↑S : Set ι))
    (hG : ∀ j, Continuous (G j)) (hχ : ∀ g, ‖χ g‖ = 1)
    (he : ∀ j g w, G j (A g w) = χ g * G j w)
    (hF : ∀ d j, y d ∈ U j → F d = G j (x d) * φ (y d))
    (hb : ∀ a j, a ∈ U j → b a = ∫ w, ‖G j w‖ ^ 2 ∂π)
    (hz : ∀ i, z i = ∫ d, F d ∂ν i)
    (ht : LowerStageTests m π x y ν l c A) :
    CylinderInduction m π x y φ ν l c z b := by
  let T (j : Fin n) (d : D) :=
    ‖G j (x d)‖ ^ 2 * (U j).indicator (fun a => ‖φ a‖ ^ 2) (y d)
  have hi (i : J) (j : Fin n) : Integrable (T j) (ν i) :=
    integrable_cylinder_product (ν i) hx hy ((hG j).norm.pow 2)
      (continuous_cylinder_square (hU j) hφ) ((hφm.norm.pow_const 2).indicator (hm j))
  refine ⟨n,U,G,F,hpart,hm,hF,hb,?_,?_,hz,Eventually.of_forall hi,fun j =>
    lower_stage_cylinder_square m ht hφ hdep (hU j) (hm j) (hfin j) (hG j) hχ (he j)⟩
  · intro i
    let R (j : Fin n) (d : D) := G j (x d) * (U j).indicator φ (y d)
    have hR : F = fun d => ∑ j, R j d := by
      funext d
      obtain ⟨j,hj,hu⟩ := hpart (y d)
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp only [R, Set.indicator_of_mem hj, hF d j hj]
      · intro k _ hk
        have hn : y d ∉ U k := fun h => hk (hu k h)
        simp [R, hn]
    rw [hR]
    exact integrable_finset_sum _ fun j _ =>
      show Integrable (R j) (ν i) from integrable_cylinder_product (ν i) hx hy (hG j)
        ((hU j).continuous_indicator hφ) (hφm.indicator (hm j))
  · intro i
    have hT : (fun d => ‖F d‖ ^ 2) = fun d => ∑ j, T j d := by
      refine funext fun d => cylinder_indicator_sum hpart (fun j => ‖G j (x d)‖ ^ 2)
        (fun a => ‖φ a‖ ^ 2) (y d) fun j hj => ?_
      rw [hF d j hj, norm_mul, mul_pow]
    rw [hT]
    exact integrable_finset_sum _ fun j _ => hi i j

theorem cylinderInduction_of_lower_stage [OpensMeasurableSpace (∀ v, Y v)]
    (hx : Measurable x) (hy : Measurable y)
    (hφ : Continuous φ) (hdep : DependsOn φ (↑B : Set ι))
    (hpart : ∀ a, ∃! j, a ∈ U j) (hU : ∀ j, IsClopen (U j))
    (hfin : ∀ j, DependsOn (fun a => a ∈ U j) (↑S : Set ι))
    (hG : ∀ j, Continuous (G j)) (hχ : ∀ g, ‖χ g‖ = 1)
    (he : ∀ j g w, G j (A g w) = χ g * G j w)
    (hF : ∀ d j, y d ∈ U j → F d = G j (x d) * φ (y d))
    (hb : ∀ a j, a ∈ U j → b a = ∫ w, ‖G j w‖ ^ 2 ∂π)
    (hz : ∀ i, z i = ∫ d, F d ∂ν i)
    (ht : LowerStageTests m π x y ν l c A) :
    CylinderInduction m π x y φ ν l c z b :=
  cylinderInduction_of_measurable_lower_stage m hx hy hφ hφ.measurable hdep hpart hU
    (fun j => (hU j).isOpen.measurableSet) hfin hG hχ he hF hb hz ht

end Manin
