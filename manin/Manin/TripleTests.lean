import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! §4, (4.8). From separated tests to their finite sums and to
compactly supported cutoffs controlling mass on a fixed rectangle. -/

namespace Manin

open Filter MeasureTheory Topology Set

variable {A V ι : Type*} [TopologicalSpace A] [TopologicalSpace V]
  [MeasurableSpace A] [MeasurableSpace V]

/-- Integral convergence on separated products with a real displacement test. -/
def TripleTests (μ : ι → Measure (A × V × ℝ)) (ν : Measure (A × V × ℝ)) (l : Filter ι) : Prop :=
  ∀ (φ : A → ℂ) (ψ : V → ℂ) (q : ℝ → ℝ), Continuous φ → Continuous ψ → Continuous q →
    HasCompactSupport ψ → HasCompactSupport q →
    Tendsto (fun i => ∫ p, φ p.1 * ψ p.2.1 * (q p.2.2 : ℂ) ∂μ i) l
      (𝓝 (∫ p, φ p.1 * ψ p.2.1 * (q p.2.2 : ℂ) ∂ν))

variable [CompactSpace A] [T2Space A] [T2Space V]
  {μ : ι → Measure (A × V × ℝ)} {ν : Measure (A × V × ℝ)} {l : Filter ι}

/-- Finiteness on compacts is only needed eventually, to integrate
the finite sum term by term. -/
theorem triple_sum_properties [OpensMeasurableSpace (A × V × ℝ)]
    [IsFiniteMeasureOnCompacts ν] (hμ : ∀ᶠ i in l, IsFiniteMeasureOnCompacts (μ i))
    (ht : TripleTests μ ν l) {n : ℕ} {φ : Fin n → A → ℂ} {ψ : Fin n → V → ℂ}
    {q : Fin n → ℝ → ℝ} {K : Set V} {L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hφ : ∀ j, Continuous (φ j)) (hψ : ∀ j, Continuous (ψ j)) (hq : ∀ j, Continuous (q j))
    (hψs : ∀ j v, v ∉ K → ψ j v = 0) (hqs : ∀ j z, z ∉ L → q j z = 0) :
    let G := fun p : A × V × ℝ => ∑ j, φ j p.1 * ψ j p.2.1 * (q j p.2.2 : ℂ)
    Continuous G ∧ HasCompactSupport G ∧
      Tendsto (fun i => ∫ p, G p ∂μ i) l (𝓝 (∫ p, G p ∂ν)) := by
  intro G
  let T (j : Fin n) (p : A × V × ℝ) := φ j p.1 * ψ j p.2.1 * (q j p.2.2 : ℂ)
  have hc (j : Fin n) : Continuous (T j) :=
    ((hφ j).comp continuous_fst).mul ((hψ j).comp continuous_snd.fst) |>.mul
      (Complex.continuous_ofReal.comp ((hq j).comp continuous_snd.snd))
  have hk := (isCompact_univ (X := A)).prod (hK.prod hL)
  have hz (j : Fin n) (p : A × V × ℝ) (hp : p ∉ univ ×ˢ K ×ˢ L) : T j p = 0 := by
    by_cases hv : p.2.1 ∈ K
    · have h : p.2.2 ∉ L := fun h => hp ⟨mem_univ _, hv, h⟩
      simp [T, hqs j _ h]
    · simp [T, hψs j _ hv]
  have hsum (ρ : Measure (A × V × ℝ)) [IsFiniteMeasureOnCompacts ρ] :
      (∫ p, G p ∂ρ) = ∑ j, ∫ p, T j p ∂ρ :=
    integral_finset_sum _ fun j _ => (hc j).integrable_of_hasCompactSupport
      (HasCompactSupport.intro' hk hk.isClosed (hz j))
  refine ⟨continuous_finset_sum _ fun j _ => hc j, ?_, ?_⟩
  · exact HasCompactSupport.intro' hk hk.isClosed fun p hp =>
      Finset.sum_eq_zero fun j _ => hz j p hp
  rw [hsum ν]
  have hlim : Tendsto (fun i => ∑ j, ∫ p, T j p ∂μ i) l (𝓝 (∑ j, ∫ p, T j p ∂ν)) :=
    tendsto_finset_sum _ fun j _ => ht (φ j) (ψ j) (q j) (hφ j) (hψ j) (hq j)
      (HasCompactSupport.intro' hK hK.isClosed (hψs j))
      (HasCompactSupport.intro' hL hL.isClosed (hqs j))
  apply hlim.congr'
  filter_upwards [hμ] with i hi
  exact (hsum (μ i)).symm

/-- A single nonnegative majorant, independent of the approximation
tolerance, has convergent real integrals. -/
theorem triple_cutoff_properties [LocallyCompactSpace V] (ht : TripleTests μ ν l)
    {K : Set V} {L : Set ℝ} (hK : IsCompact K) (hL : IsCompact L) :
    ∃ c : A × V × ℝ → ℝ, Continuous c ∧ HasCompactSupport c ∧ (∀ p, 0 ≤ c p) ∧
      (∀ a v z, v ∈ K → z ∈ L → c (a,v,z) = 1) ∧
      Tendsto (fun i => ∫ p, c p ∂μ i) l (𝓝 (∫ p, c p ∂ν)) := by
  obtain ⟨f, hf, _, hfc, hfn⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (by simp)
  obtain ⟨g, hg, _, hgc, hgn⟩ :=
    exists_continuous_one_zero_of_isCompact hL isClosed_empty (by simp)
  let c (p : A × V × ℝ) := f p.2.1 * g p.2.2
  refine ⟨c, (f.continuous.comp continuous_snd.fst).mul (g.continuous.comp continuous_snd.snd),
    ?_, fun p => mul_nonneg (hfn _).1 (hgn _).1, ?_, ?_⟩
  · have hk := (isCompact_univ (X := A)).prod
      ((show IsCompact (tsupport f) from hfc).prod (show IsCompact (tsupport g) from hgc))
    apply HasCompactSupport.of_support_subset_isCompact hk
    intro p hp
    have hn : f p.2.1 * g p.2.2 ≠ 0 := hp
    exact ⟨mem_univ _, subset_closure (left_ne_zero_of_mul hn),
      subset_closure (right_ne_zero_of_mul hn)⟩
  · intro a v z hv hz
    simp [c, show f v = 1 from hf hv, show g z = 1 from hg hz]
  · have hfC := hfc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
    have h := ht (fun _ => 1) (fun v => (f v : ℂ)) g continuous_const
      (Complex.continuous_ofReal.comp f.continuous) g.continuous hfC hgc
    simp only [one_mul, ← Complex.ofReal_mul, integral_complex_ofReal] at h
    exact Filter.tendsto_ofReal_iff.mp h

end Manin
