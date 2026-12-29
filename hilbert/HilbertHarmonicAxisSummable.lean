import HilbertHarmonicAxisHolomorphic
import Mathlib.Analysis.PSeries

/-! §22, v1 line 5097. Absolute convergence of the series with
classical Fourier coefficients in the unitary variable. The same
coefficients give the continuation of the rational tensor evaluation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke

theorem harmonic_axis_abs (a : ℕ → ℂ) {C : ℝ} {d : ℕ}
    (growth : ∀ i : ℕ, ‖a i‖ ≤ C * ((i : ℝ) + 1)^d)
    {s : ℂ} (hs : (d : ℝ) + 1 < s.re) :
    Summable (fun i : ℕ => ‖a i / (↑((i:ℝ)+1):ℂ)^s‖) := by
  have h := Real.summable_nat_rpow.mpr
    (show (d:ℝ) - s.re < -1 by linarith)
  have h' : Summable (fun i : ℕ => ((i:ℝ)+1)^((d:ℝ)-s.re)) := by
    simpa using (summable_nat_add_iff 1).mpr h
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) ?_ (h'.mul_left C)
  intro i
  have hp : 0 < (i:ℝ) + 1 := by positivity
  change ‖a i / (↑((i:ℝ)+1):ℂ)^s‖ ≤ C * ((i:ℝ)+1)^((d:ℝ)-s.re)
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hp,
    Real.rpow_sub hp, Real.rpow_natCast, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (growth i) (Real.rpow_nonneg hp.le _)

theorem harmonic_axis_dirichlet (a : ℕ → ℂ) (r : ℕ)
    (growth : ∃ (C : ℝ) (d : ℕ), ∀ i : ℕ, ‖a i‖ ≤ C * ((i:ℝ)+1)^d) :
    ∃ B : ℝ, ∀ z : ℂ, B < z.re → Summable
      (fun i => a i / (↑((i:ℝ)+1):ℂ)^(z+((r:ℂ)-1/2))) := by
  obtain ⟨C,d,h⟩ := growth
  refine ⟨(d:ℝ)+3/2-r, fun z hz => (harmonic_axis_abs a h
    (s := z + ((r:ℂ)-1/2)) ?_).of_norm⟩
  simp
  linarith

open NumberField MeasureTheory
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))
variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (E : Finset P)
local notation "u₀" => (fun v : E => harmonicAxisNew M J σ v)
variable (Φ : TraceQuotient ℚ → MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ)
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
theorem harmonic_axis_adelic_polynomial
    (outside : ∀ g : G, ∀ y ∈ omittedUnits E, Φ (q (g*(y,1))) u₀ = Φ (q g) u₀)
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (n : ℕ)
    (weight : harmonicArchPoint (fun _ => 2*n+1) (fun y => Φ y u₀))
    (unram : ∀ v ∉ E, ((J v).label (σ v)).1 = 0)
    (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (hc : Continuous (fun y => Φ y u₀))
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => Φ y u₀)
    (growth : ∃ (C : ℝ) (k : ℕ), ∀ i : ℕ,
      ‖harmonicQCoefficient (harmonicUpperAxis n (fun y => Φ y u₀)) i‖ ≤ C * ((i:ℝ)+1)^k) :
    let f := fun t => harmonicAxisEval M σ E Φ n t u₀
    let L := harmonicAxisContinuation f (n+1)
    harmonicAxisData f (n+1) L ∧
    harmonicStandardFE 1 (fun a : Nat.Primes => a.val) (fun _ : Unit => 2*(n+1))
      (fun a => (J (harmonicRatPlace a.val)).label (σ (harmonicRatPlace a.val))) L := by
  have hf := harmonic_axis_eval_fourier ν n M σ E Φ u₀ N hn v hc rep
  obtain ⟨B,dir⟩ := harmonic_axis_dirichlet _ (n+1) growth
  exact harmonic_axis_adelic_series M J σ E Φ outside act n weight unram hf B dir

end QuadraticTwists.Hilbert.Hecke
