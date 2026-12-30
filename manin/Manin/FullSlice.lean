import Manin.TripleApprox
import Manin.TripleTests
import Manin.VagueCutoff
import Manin.LimitSlice
import Manin.DiscreteSlice

/-! §4, (4.8). A fixed continuous cutoff controls both approximation
errors. No global mass bound is assumed for the rescaled measures. -/

namespace Manin

open MeasureTheory Topology Set Filter

variable {A V P ι : Type*} [MeasurableSpace A] [MeasurableSpace V]
    [TopologicalSpace A] [TopologicalSpace V] [CompactSpace A] [T2Space A]
    [T2Space V] [LocallyCompactSpace V] [OpensMeasurableSpace (A × V × ℝ)]

/-- Vague convergence tested against complex continuous functions with
compact support, together with local finiteness on the limiting tail. -/
def SliceConvergence (μ : ι → Measure (A × V × ℝ)) (ν : Measure (A × V × ℝ))
    (l : Filter ι) : Prop :=
  IsFiniteMeasureOnCompacts ν ∧ (∀ᶠ i in l, IsFiniteMeasureOnCompacts (μ i)) ∧
    ∀ F : A × V × ℝ → ℂ, Continuous F → HasCompactSupport F →
      Tendsto (fun i => ∫ p, F p ∂μ i) l (𝓝 (∫ p, F p ∂ν))

theorem sliceConvergence_of_tripleTests {μ : ι → Measure (A × V × ℝ)}
    {ν : Measure (A × V × ℝ)} {l : Filter ι} [IsFiniteMeasureOnCompacts ν]
    (hμ : ∀ᶠ i in l, IsFiniteMeasureOnCompacts (μ i))
    (ht : TripleTests μ ν l) : SliceConvergence μ ν l := by
  refine ⟨inferInstance, hμ, ?_⟩
  intro F hF hFk
  let K := (fun p : A × V × ℝ => p.2.1) '' tsupport F
  let L := (fun p : A × V × ℝ => p.2.2) '' tsupport F
  have hK : IsCompact K := hFk.image continuous_snd.fst
  have hL : IsCompact L := hFk.image continuous_snd.snd
  have hs : ∀ a v z, (v,z) ∉ K ×ˢ L → F (a,v,z) = 0 := by
    intro a v z h
    by_contra hn
    have hm : (a,v,z) ∈ tsupport F := subset_closure hn
    exact h ⟨mem_image_of_mem _ hm, mem_image_of_mem _ hm⟩
  obtain ⟨L',hL',hsub,ha⟩ := exists_triple_approximation hF hK hL hs
  obtain ⟨c,hc,hck,hn,h1,hl⟩ := triple_cutoff_properties ht hK hL'
  apply tendsto_integral_of_cutoff hμ hF hFk hc hck hl
  intro δ hd
  obtain ⟨n,φ,ψ,q,hφ,hψ,hq,hψs,hqs,he⟩ := ha δ hd
  obtain ⟨hG,hGk,hlim⟩ := triple_sum_properties hμ ht hK hL' hφ hψ hq hψs hqs
  refine ⟨_, hG, hGk, ?_, hlim⟩
  rintro ⟨a,v,z⟩
  by_cases hm : (v,z) ∈ K ×ˢ L'
  · rw [h1 a v z hm.1 hm.2, mul_one]
    exact he a v z
  have hz : F (a,v,z) = 0 := hs a v z (fun hv => hm ⟨hv.1, hsub hv.2⟩)
  have hzero (i : Fin n) : φ i a * ψ i v * (q i z : ℂ) = 0 := by
    by_cases hv : v ∈ K
    · simp [hqs i z (fun h => hm ⟨hv, h⟩)]
    · simp [hψs i v hv]
  simp only [hz, hzero, Finset.sum_const_zero, sub_zero, norm_zero]
  exact mul_nonneg hd.le (hn (a,v,z))

variable [SMul ℝ V] [MeasurableSingletonClass A] [MeasurableSingletonClass V]
    {D : CountingData P A V}

theorem sliceConvergence_of_vagueProducts (hβ : 0 ≤ D.beta) (hp : VagueProducts D) :
    SliceConvergence (discreteSlice D) (limitSlice D) atTop := by
  letI := isFiniteMeasureOnCompacts_limitSlice D
  apply sliceConvergence_of_tripleTests
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    exact isFiniteMeasureOnCompacts_discreteSlice D hB
  intro φ ψ q hφ hψ hq hkψ hkq
  obtain ⟨R,hR⟩ := exists_displacement_cutoff hkq
  rw [integral_limitSlice hβ φ ψ q]
  refine (hp φ ψ hφ hψ hkψ q hq hkq R hR).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
  exact (integral_discreteSlice D φ ψ hB hR).symm

end Manin
