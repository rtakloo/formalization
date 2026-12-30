import Manin.JointSum
import Manin.JointMean
import Manin.ApproxLimit
import Manin.ProductApprox

/-! §4, p. 30. Pass from product tests in (4.1) to joint tests by
uniform approximation on a fixed compact set. Uniform box masses
control the discrete sums on the whole filter of translates. -/

namespace Manin

open Filter MeasureTheory Topology Set

variable {P A V ι : Type*} [MeasurableSpace A] [TopologicalSpace A] [CompactSpace A]
    [T2Space A] [OpensMeasurableSpace A] [MeasurableSpace V] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [BorelSpace V] {D : CountingData P A V} {κ : V →L[ℝ] ℝ}
    {dt : Measure V} [IsFiniteMeasureOnCompacts dt] {l : Filter ι} {t : ι → V}

theorem tendsto_jointSum_products (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (ht : TranslatedAlong D dt l t)
    {n : ℕ} {φ : Fin n → A → ℂ} {ψ : Fin n → V → ℂ}
    {K : Set V} (hK : IsCompact K) (hφ : ∀ i, Continuous (φ i))
    (hψ : ∀ i, Continuous (ψ i)) (hs : ∀ i v, v ∉ K → ψ i v = 0) :
    Tendsto (fun j => jointSum D (fun z => ∑ i, φ i z.1 * ψ i z.2) (t j)) l
      (𝓝 (jointMean D dt (fun z => ∑ i, φ i z.1 * ψ i z.2))) := by
  simp only [jointSum_products hh φ ψ hK hs, jointMean_products D dt hK hφ hψ hs]
  refine tendsto_finset_sum _ fun i _ => ?_
  exact tendsto_complexWeight hh ht (hφ i) (hψ i) (HasCompactSupport.intro' hK hK.isClosed (hs i))

/-- Joint test limit with the same adelic measure and coefficient β. -/
theorem tendsto_jointSum (hh : ∀ x, κ (D.multiheight x) = Real.log (D.height x))
    (hb : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r))
    (ht : TranslatedAlong D dt l t)
    {F : A × V → ℂ} {K : Set V} (hF : Continuous F) (hK : IsCompact K)
    (hs : ∀ a v, v ∉ K → F (a,v) = 0) :
    Tendsto (fun i => jointSum D F (t i)) l (𝓝 (jointMean D dt F)) := by
  obtain ⟨M, hM, hdisc⟩ := jointSum_error hh hb hK
  have hN : 0 ≤ |D.beta| * D.omega.real univ * dt.real K :=
    mul_nonneg (mul_nonneg (abs_nonneg _) measureReal_nonneg) measureReal_nonneg
  refine tendsto_of_uniform_approximation hM hN fun δ hd => ?_
  obtain ⟨n, φ, ψ, hφ, hψ, hz, he⟩ := exists_product_approximation hF hK hs δ hd
  let G := fun z : A × V => ∑ i, φ i z.1 * ψ i z.2
  have hG : Continuous G := continuous_finset_sum _ fun i _ =>
    ((hφ i).comp continuous_fst).mul ((hψ i).comp continuous_snd)
  have hg : ∀ a v, v ∉ K → G (a,v) = 0 := by
    intro a v hv
    exact Finset.sum_eq_zero fun i _ => by simp [hz i v hv]
  exact ⟨_, _, tendsto_jointSum_products hh ht hK hφ hψ hz,
    fun j => hdisc F G hs hg δ hd.le he (t j), jointMean_error D dt hK hF hG hs hg he⟩

end Manin
