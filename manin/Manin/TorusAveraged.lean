import Manin.TorusBrauer
import Manin.SmallBumps

/-! Proposition 8.4. Evaluate the finite main term of the character
expansion and choose a normalized bump in a common kernel. -/

namespace Manin
open Filter MeasureTheory Set Topology
open scoped ComplexConjugate

variable {B E X : Type*} [TopologicalSpace X] {e : E → X → ℂ}

theorem torus_averaged [Fintype E] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (ω : Measure X) [IsFiniteMeasure ω]
    {ev : B → X → ℂ} {sT β : ℕ} {φ : X → ℂ} {c : E → ℂ}
    (hs : MeasurableSet (brauerSet ev)) (he : ∀ i, Continuous (e i))
    (hsum : ∀ x, (sT : ℂ) * (∑ i, e i x) =
      (brauerSet ev).indicator (fun _ => (β : ℂ)) x)
    (hφ : Continuous φ) (hc : ∀ i, c i = 1) (P : ℂ) :
    (sT : ℂ) * (∑ i, c i * (∫ x, φ x * e i x ∂ω)) * P =
      (β : ℂ) * (∫ x in brauerSet ev, φ x ∂ω) * P := by
  have hi (i : E) : Integrable (fun x => φ x * e i x) ω :=
    (hφ.mul (he i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [hc, one_mul]
  apply congrArg (fun z : ℂ => z * P)
  rw [← integral_finset_sum _ (fun i _ => hi i), ← integral_indicator hs,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (sT : ℂ) * (∑ i, φ x * e i x) = (β : ℂ) * (brauerSet ev).indicator φ x
  rw [← Finset.mul_sum, mul_left_comm (sT : ℂ), hsum x]
  by_cases hx : x ∈ brauerSet ev <;> simp [hx, mul_comm]

variable {G : Type*} {χ : E → G → ℂ}

theorem torus_common_kernel [Finite E] [One G] [TopologicalSpace G] {ι : G → X}
    (he : ∀ i, IsLocallyConstant (e i)) (hι : Continuous ι)
    (hχ : ∀ i g, e i (ι g) = χ i g) (h1 : ∀ i, χ i 1 = 1) :
    {g | ∀ i, χ i g = 1} ∈ 𝓝 (1 : G) := by
  change ∀ᶠ g in 𝓝 (1 : G), ∀ i, χ i g = 1
  refine eventually_all.mpr fun i => ?_
  simpa only [Function.comp_apply, hχ, h1] using
    ((he i).comp_continuous hι).eventually_eq (1 : G)

theorem torus_bump_coefficient [TopologicalSpace G] [MeasurableSpace G]
    {dg : Measure G} {f : G → ℝ} (hf : tsupport f ⊆ {g | ∀ i, χ i g = 1})
    (hn : (∫ g, f g ∂dg) = 1) (i : E) :
    (∫ g, (f g : ℂ) * conj (χ i g) ∂dg) = 1 := by
  have h : (fun g => (f g : ℂ) * conj (χ i g)) = fun g => (f g : ℂ) := by
    funext g
    by_cases hg : f g = 0
    · simp [hg]
    have hk : ∀ j, χ j g = 1 := hf (subset_closure (show g ∈ Function.support f from hg))
    simp [hk i]
  rw [h, integral_complex_ofReal, hn, Complex.ofReal_one]

theorem exists_torus_bump [Finite E] [One G] [TopologicalSpace G] [T2Space G]
    [LocallyCompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (dg : Measure G) [IsFiniteMeasureOnCompacts dg] [Measure.IsOpenPosMeasure dg]
    {ι : G → X} (he : ∀ i, IsLocallyConstant (e i)) (hι : Continuous ι)
    (hχ : ∀ i g, e i (ι g) = χ i g) (h1 : ∀ i, χ i 1 = 1)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ f : G → ℝ, Continuous f ∧ HasCompactSupport f ∧ (∀ g, 0 ≤ f g) ∧
      tsupport f ⊆ U ∧ (∫ g, f g ∂dg) = 1 ∧
      (∀ g ∈ tsupport f, ∀ i, χ i g = 1) ∧
      ∀ i, (∫ g, (f g : ℂ) * conj (χ i g) ∂dg) = 1 := by
  have hk := torus_common_kernel he hι hχ h1
  obtain ⟨f,hf,hc,hp,hs,hn⟩ := exists_normalized_bump dg 1 (inter_mem hU hk)
  have h : tsupport f ⊆ {g | ∀ i, χ i g = 1} := hs.trans inter_subset_right
  exact ⟨f,hf,hc,hp,hs.trans inter_subset_left,hn,fun _ hg => h hg,
    torus_bump_coefficient h hn⟩

end Manin
