import Manin.Truncation
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Topology.UrysohnsLemma

/-! §4 of arXiv:2612.37749v1, bounded intervals following (4.8).
The passage from vague convergence to tests with interval endpoints
remains an input. The argument below removes the support restriction in
the Picard variable and evaluates the exponential weight. -/

namespace Manin

open Filter Topology MeasureTheory

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V] [SMul ℝ V]
  [TopologicalSpace V]

/-- Compact control from (1.6) and the support of the limiting slice measure. -/
def CompactControl (D : CountingData P A V) : Prop :=
  ∃ K : Set V, IsCompact K ∧ (∀ᵐ v ∂D.sigma, v ∈ K) ∧
    ∀ B : ℝ, 2 ≤ B → ∀ x ∈ D.window B, (Real.log B)⁻¹ • D.multiheight x ∈ K

/-- For B positive, the height cutoff is exactly z ∈ [a,c], where
z = log H(x) − log B. The upper endpoint is imposed by the finite window. -/
noncomputable def intervalPoints (D : CountingData P A V) (B a c : ℝ) : Finset P :=
  (D.window (B * Real.exp c)).filter fun x => a ≤ Real.log (D.height x) - Real.log B

variable [TopologicalSpace A]

/-- Open consequence of (4.8) for products with an interval indicator.
The z-test is real and continuous. The endpoint approximation still needs
proof, using that Lebesgue measure has no atoms. -/
def IntervalTests (D : CountingData P A V) : Prop :=
  ∀ (φ : A → ℂ) (ψ : V → ℂ), Continuous φ → Continuous ψ → HasCompactSupport ψ →
    ∀ (a c : ℝ), a < c → ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun B : ℝ =>
        (∑ x ∈ intervalPoints D B a c, φ (D.adelic x) * ψ ((Real.log B)⁻¹ • D.multiheight x) *
          ((f (Real.log (D.height x) - Real.log B) / D.height x : ℝ) : ℂ)) /
            ((Real.log B ^ (D.b - 1) : ℝ) : ℂ))
        atTop (𝓝 (((∫ z in Set.Icc a c, f z : ℝ) : ℂ) *
          ((D.beta : ℂ) * (∫ x, φ x ∂D.omega) * (∫ v, ψ v ∂D.sigma))))

/-- Apply interval convergence to a compact cutoff of ψ and to f(z) = exp z.
On the slab the cutoff is one, and exp z / H(x) = 1 / B. -/
theorem slabLimits_of_intervalTests [LocallyCompactSpace V] [T2Space V]
    {D : CountingData P A V} (hi : IntervalTests D) (hk : CompactControl D) :
    SlabLimits D := by
  intro φ ψ hφ hψ n hn
  obtain ⟨K, hK, hσ, hw⟩ := hk
  obtain ⟨g, hg, _, hgc, _⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  let χ : V → ℂ := fun v => g v • ψ v
  have hχ : Continuous χ := g.continuous.smul hψ
  have hc : HasCompactSupport χ := hgc.smul_right (f' := ψ)
  have heq (v : V) (hv : v ∈ K) : χ v = ψ v := by
    have hg1 : g v = 1 := hg hv
    simp [χ, hg1]
  have hInt : (∫ v, χ v ∂D.sigma) = ∫ v, ψ v ∂D.sigma :=
    integral_congr_ae (hσ.mono heq)
  have ha : -(n : ℝ) < 0 := neg_lt_zero.mpr (by exact_mod_cast hn)
  have h := hi φ χ hφ hχ hc _ 0 ha Real.exp Real.continuous_exp
  rw [hInt, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha.le,
    integral_exp, Real.exp_zero, Complex.ofReal_sub, Complex.ofReal_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with B hB
  have hBpos : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hs : intervalPoints D B (-(n : ℝ)) 0 = slab D n B := by
    simp [intervalPoints, slab]
  rw [hs, testSum, scale, Complex.ofReal_mul, div_mul_eq_div_div]
  apply congrArg (fun t : ℂ => t / ((Real.log B ^ (D.b - 1) : ℝ) : ℂ))
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hwx := hw B hB x (Finset.mem_filter.mp hx).1
  have hex : Real.exp (Real.log (D.height x) - Real.log B) / D.height x = 1 / B := by
    rw [Real.exp_sub, Real.exp_log (D.height_pos x), Real.exp_log hBpos,
      div_right_comm, div_self (D.height_pos x).ne']
  rw [heq _ hwx, hex, Complex.ofReal_div, Complex.ofReal_one, mul_one_div]

end Manin
