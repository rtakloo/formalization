import Manin.CylinderTests
import Manin.CylinderPartition

/-! §6.1, Steps 2 and 3. After averaging over whole slices the same
quantity can be tested on any finite list of allowed places. The lower
stage controls the moments on the partition by the local operators. -/

namespace Manin

open MeasureTheory Filter Topology
open scoped Classical

variable {ι J D X H E : Type*} {Y : ι → Type*}
    [∀ v, TopologicalSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace D]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]
    {π : Measure X} {x : D → X} {y : D → (∀ v, Y v)}
    {ν : J → Measure D} {l : Filter J} {c : ℝ} {R : H → X → X}
    {B bad : Finset ι} {φ : (∀ v, Y v) → ℂ}

/-- When the quotient has mass one, constant tests recover the mass limit. -/
theorem tendsto_mass_of_lower_stage [IsProbabilityMeasure π]
    (ht : LowerStageTests m π x y ν l c R) :
    Tendsto (fun i => (ν i).real Set.univ) l (𝓝 c) := by
  have h := lower_stage_real m ht (K := fun _ => 1) (h := fun _ => 1) (B := ∅)
    continuous_const (fun _ _ => rfl) continuous_const (fun _ _ _ => rfl)
  simpa [integral_const] using h

omit [∀ v, TopologicalSpace (Y v)] in
/-- Extend a finite tuple by one fixed point outside the test coordinates.
The extension is measurable with respect to the product sigma-algebra. -/
theorem exists_measurable_square_factor (hφ : Measurable φ) (hdep : DependsOn φ (↑B : Set ι))
    (a₀ : ∀ v, Y v) :
    ∃ f : (∀ v : B, Y v) → ℝ, Measurable f ∧ (∀ a, 0 ≤ f a) ∧
      ∀ a, ‖φ a‖ ^ 2 = f (B.restrict a) := by
  refine ⟨fun z => ‖φ (Function.updateFinset a₀ B z)‖ ^ 2,
    (hφ.comp measurable_updateFinset).norm.pow_const 2, fun _ => sq_nonneg _, fun a => ?_⟩
  have he : φ a = φ (Function.updateFinset a₀ B (B.restrict a)) := by
    refine hdep fun v hv => ?_
    exact (congrFun (Function.restrict_updateFinset a₀ (B.restrict a)) ⟨v,hv⟩).symm
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) he

variable [SeminormedAddCommGroup E] [CompactSpace X] [OpensMeasurableSpace X]
    [∀ v, CompactSpace (Y v)] [OpensMeasurableSpace (∀ v, Y v)]
    [∀ i, IsFiniteMeasure (ν i)]
    {A : ∀ v, Y v → E → E} {P : Finset ι → E → Prop} {Φ : E}
    {Ω : ∀ v, Set (Y v)} {ρ : ℝ} {χ : H → ℂ} {z : J → ℂ}

/-- The representatives are functions on the quotient, so their values at
sampled points are fixed independently of the partition. -/
theorem slice_vanishing_of_lower_stage (eval : E → X → ℂ)
    (hc : Tendsto (fun i => (ν i).real Set.univ) l (𝓝 c)) (hc₀ : 0 ≤ c)
    (hx : Measurable x) (hy : Measurable y)
    (hφ : Continuous φ) (hdep : DependsOn φ (↑B : Set ι))
    (hΩ : ∀ v, MeasurableSet (Ω v)) (hdiv : ¬ Summable (fun v => (m v).real (Ω v)))
    (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hΦ : P ∅ Φ)
    (hA : ∀ v ∉ bad, IsLocallyConstant (A v))
    (hstep : ∀ v ∉ bad, ∀ S : Finset ι, v ∉ S → ∀ w, P S w → ∀ a : Y v,
      P (insert v S) (A v a w) ∧
      (a ∈ Ω v → ‖A v a w‖ ≤ ρ * ‖w‖) ∧ (a ∉ Ω v → ‖A v a w‖ ≤ ‖w‖))
    (hχ : ∀ g, ‖χ g‖ = 1)
    (hrep : ∀ S w, P S w → Continuous (eval w) ∧ (‖w‖ ^ 2 = ∫ r, ‖eval w r‖ ^ 2 ∂π) ∧
      ∀ g r, eval w (R g r) = χ g * eval w r)
    (hz : ∀ L : List ι, L.Nodup → Disjoint L.toFinset (B ∪ bad) → ∀ i,
      z i = ∫ d, eval (sliceProduct A L (y d) Φ) (x d) * φ (y d) ∂ν i)
    (ht : LowerStageTests m π x y ν l c R) :
    Tendsto z l (𝓝 0) := by
  obtain ⟨a₀,_⟩ := nonempty_of_measure_ne_zero (μ := Measure.infinitePi m)
    (s := Set.univ) (by simp)
  obtain ⟨f,hf,hf₀,hfac⟩ := exists_measurable_square_factor hφ.measurable hdep a₀
  have hi : Integrable (fun a => ‖φ a‖ ^ 2) (Measure.infinitePi m) :=
    (hφ.norm.pow 2).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  refine slice_vanishing_of_cylinders (π := π) (x := x) (y := y) m hc hc₀ hf hf₀ hfac hi
    hΩ hdiv hρ hρ₁ hΦ hstep ?_
  intro L hL hd
  have hgood (v : ι) (hv : v ∈ L) : v ∉ bad := fun h => Finset.disjoint_left.mp hd
    (List.mem_toFinset.mpr hv) (Finset.mem_union_right _ h)
  obtain ⟨n,U,a,hpart,hU,hfin,_,hconst⟩ :=
    exists_slice_cylinder_partition A L (fun v hv => hA v (hgood v hv))
  let w (j : Fin n) := sliceProduct A L (a j) Φ
  have hw (j : Fin n) : P L.toFinset (w j) :=
    (sliceProduct_le_prod hρ hΦ hL (fun v hv => hstep v (hgood v hv)) (a j)).1
  have hr (j : Fin n) := hrep _ _ (hw j)
  refine cylinderInduction_of_lower_stage (G := fun j => eval (w j))
    (F := fun d => eval (sliceProduct A L (y d) Φ) (x d) * φ (y d))
    m hx hy hφ hdep hpart hU hfin (fun j => (hr j).1) hχ
    (fun j => (hr j).2.2) ?_ ?_ (hz L hL hd) ht
  · intro d j hj
    exact congrArg (fun u => eval u (x d) * φ (y d)) (hconst (y d) j hj Φ)
  · intro u j hj
    rw [hconst u j hj Φ]
    exact (hr j).2.1

end Manin
