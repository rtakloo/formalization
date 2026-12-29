import HilbertHarmonicAxisSummable
import HilbertHarmonicQBound

/-! §22, v1 line 5097. From the strip estimate on the actual
fixed-level realization to the shifted Dirichlet series. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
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

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "Q" => TraceQuotient ℚ

theorem harmonic_strip_coefficients (n : ℕ) (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (φ : Q → ℂ) (hc : Continuous φ)
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] φ)
    (k : ℕ)
    (low : ∃ C : ℝ, ∀ i : ℕ, ∀ z : ℂ, z.im = ((i:ℝ)+1)⁻¹ → |z.re| ≤ 1 →
      ‖harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1)
        ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) N hn v.property⟩) z‖ ≤ C * ((i:ℝ)+1)^k) :
    harmonicArchPoint (fun _ => 2*n+1) φ ∧
    ∃ C : ℝ, ∀ i : ℕ, ‖harmonicQCoefficient (harmonicUpperAxis n φ) i‖ ≤ C * ((i:ℝ)+1)^k := by
  let w : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
    ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) N hn v.property⟩
  have he : ⇑(harmonicRealization ν (fun _ => 2*n+1) w) = φ :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν (fun _ => 2*n+1) w).symm.trans rep)
      (harmonicRealization ν (fun _ => 2*n+1) w).continuous hc
  rw [← he]
  have point := harmonic_realization_point ν (fun _ => 2*n+1) w
  have per := harmonic_axis_period n _ N
    ((harmonic_realization_level ν (fun _ => 2*n+1) N w).mp v.property)
  exact ⟨point,harmonic_q_polynomial _ per (harmonic_upper_hol n _ point)
    (harmonic_strip_zero _ per (harmonic_upper_strip ν n w)) k low⟩

variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (E : Finset P)
local notation "u₀" => (fun v : E => harmonicAxisNew M J σ v)
variable (Φ : TraceQuotient ℚ → MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ)
theorem harmonic_axis_strip_series
    (outside : ∀ g : G, ∀ y ∈ omittedUnits E, Φ (q (g*(y,1))) u₀ = Φ (q g) u₀)
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (n : ℕ)
    (unram : ∀ v ∉ E, ((J v).label (σ v)).1 = 0)
    (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (hc : Continuous (fun y => Φ y u₀))
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => Φ y u₀)
    (k : ℕ)
    (low : ∃ C : ℝ, ∀ i : ℕ, ∀ z : ℂ, z.im = ((i:ℝ)+1)⁻¹ → |z.re| ≤ 1 →
      ‖harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1)
        ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) N hn v.property⟩) z‖ ≤ C * ((i:ℝ)+1)^k) :
    let f := fun t => harmonicAxisEval M σ E Φ n t u₀
    let L := harmonicAxisContinuation f (n+1)
    harmonicAxisData f (n+1) L ∧
    harmonicStandardFE 1 (fun a : Nat.Primes => a.val) (fun _ : Unit => 2*(n+1))
      (fun a => (J (harmonicRatPlace a.val)).label (σ (harmonicRatPlace a.val))) L ∧
    ∀ z : ℂ, max 1 ((k:ℝ)+3/2-(n+1:ℕ)) < z.re →
      HasSum (fun i : ℕ => harmonicQCoefficient (harmonicUpperAxis n (fun y => Φ y u₀)) i /
        (↑((i:ℝ)+1):ℂ)^(z+((↑(n+1:ℕ):ℂ)-1/2))) (L z) := by
  intro f L
  obtain ⟨weight,C,hC⟩ := harmonic_strip_coefficients ν n N hn v _ hc rep k low
  have h := harmonic_axis_adelic_polynomial M J σ E Φ ν outside act n weight unram N hn v hc rep
    ⟨C,k,hC⟩
  refine ⟨h.1,h.2,fun z hz => ?_⟩
  obtain ⟨hz₁,hz₂⟩ := max_lt_iff.mp hz
  let s := z+((↑(n+1:ℕ):ℂ)-1/2)
  have hs : (k:ℝ)+1 < s.re := by
    simp [s] at hz₂ ⊢
    linarith
  have hd := (harmonic_axis_abs _ hC hs).of_norm.hasSum
  have hf := harmonic_axis_eval_fourier ν n M σ E Φ u₀ N hn v hc rep
  have he : L z = _ := harmonic_axis_series hf (r:=n+1) hz₁ hd
  rw [he]
  exact hd

end QuadraticTwists.Hilbert.Hecke
