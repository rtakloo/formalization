import HilbertMellinGood
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter
open scoped ComplexConjugate Topology
variable {F : Type} [Field F] [NumberField F]

theorem goodEuler_real (w : FinitePlace F) (a : ℂ)
    (ha : conj (a + a⁻¹) = a + a⁻¹) (hn : a ≠ 0) (x : ℝ) :
    conj (goodEuler w a a⁻¹ x) = goodEuler w a a⁻¹ x := by
  let t := (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) ^ (-(x : ℂ))
  have ht : conj t = t := by
    have h := Complex.conj_cpow ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) : ℂ) (-(x:ℂ))
      (by rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne)
    simpa [t] using h.symm
  have he : goodEuler w a a⁻¹ x = (1 - (a+a⁻¹)*t + t^2)⁻¹ := by
    unfold goodEuler
    rw [← mul_inv]
    change ((1-a*t)*(1-a⁻¹*t))⁻¹ = _
    congr 1
    field_simp
    ring
  rw [he,map_inv₀,map_add,map_sub,map_one,map_mul,ha,ht,map_pow,ht]

theorem spectralReality (E : Finset (FinitePlace F))
    (α : {w : FinitePlace F // w ∉ E} → ℂ)
    (hn : ∀ w, α w ≠ 0) (ha : ∀ w, conj (α w + (α w)⁻¹) = α w + (α w)⁻¹)
    (L : ℂ → ℂ) (hf : Differentiable ℂ L) (B : ℝ)
    (hp : ∀ u : ℂ, B < u.re →
      HasProd (fun w : {w : FinitePlace F // w ∉ E} => goodEuler w.val (α w) (α w)⁻¹ u) (L u))
    (x : ℝ) : conj (L x) = L x := by
  have h : AnalyticOnNhd ℝ (fun t : ℝ => L t) Set.univ := by
    intro t _
    exact ((hf.analyticAt (t:ℂ)).restrictScalars : AnalyticAt ℝ L (t:ℂ)).comp
      (Complex.ofRealCLM.analyticAt t)
  have hc : AnalyticOnNhd ℝ (fun t : ℝ => conj (L t)) Set.univ :=
    fun t ht => (Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp (h t ht)
  have he : (fun t : ℝ => conj (L t)) =ᶠ[𝓝 (B+1)] (fun t : ℝ => L t) := by
    filter_upwards [lt_mem_nhds (show B < B + 1 by linarith)] with y hy
    have hu := hp y hy
    have hv := hu.map (starRingEnd ℂ) Complex.continuous_conj
    simp only [Function.comp_def,goodEuler_real _ _ (ha _) (hn _)] at hv
    exact hv.unique hu
  exact hc.eqOn_of_preconnected_of_eventuallyEq h isPreconnected_univ (Set.mem_univ _) he (Set.mem_univ x)

end QuadraticTwists.Hilbert.Hecke
