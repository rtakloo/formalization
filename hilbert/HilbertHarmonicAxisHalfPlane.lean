import HilbertHarmonicStripSeries
import HilbertHarmonicLowHeight
import HilbertMixedEulerContinuation

/-! §22, v1 line 5097. A uniform half-plane for the shifted
series of the actual tensor, and uniqueness from real arguments. -/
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

/-- It suffices to identify the scaled series on a real ray.
The scalar can retain a first Fourier coefficient. -/
theorem harmonic_axis_real_unique {F : ℝ → ℂ} {r : ℕ} {L G' : ℂ → ℂ}
    (data : harmonicAxisData F r L) (a : ℕ → ℂ)
    (series : ∀ z : ℂ, 5/2 < z.re → HasSum
      (fun i : ℕ => a i / (↑((i:ℝ)+1):ℂ)^(z+((r:ℂ)-1/2))) (L z))
    (c : ℂ) (hG : Differentiable ℂ G') (B : ℝ)
    (ray : ∀ x : ℝ, B < x → HasSum
      (fun i : ℕ => a i / (↑((i:ℝ)+1):ℂ)^((x:ℂ)+((r:ℂ)-1/2))) (c * G' x)) :
    L = fun z => c * G' z := by
  have hL := data.2.2.2.1
  have h : Differentiable ℂ (fun z => c * G' z) := hG.const_mul _
  funext z
  refine (hL.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (h.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ _)
    (mixed_real_ray_freq (max (5/2) B) ?_) (Set.mem_univ z)
  intro x hx
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hx
  exact (series x h₁).unique (ray x h₂)


variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (E : Finset P)
local notation "u₀" => (fun v : E => harmonicAxisNew M J σ v)
variable (Φ : TraceQuotient ℚ → MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ)
theorem harmonic_axis_half_plane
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
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => Φ y u₀) :
    let f := fun t => harmonicAxisEval M σ E Φ n t u₀
    let L := harmonicAxisContinuation f (n+1)
    harmonicAxisData f (n+1) L ∧
    harmonicStandardFE 1 (fun a : Nat.Primes => a.val) (fun _ : Unit => 2*(n+1))
      (fun a => (J (harmonicRatPlace a.val)).label (σ (harmonicRatPlace a.val))) L ∧
    ∀ z : ℂ, 5/2 < z.re →
      let term := fun i : ℕ => harmonicQCoefficient (harmonicUpperAxis n (fun y => Φ y u₀)) i /
        (↑((i:ℝ)+1):ℂ)^(z+((↑(n+1:ℕ):ℂ)-1/2))
      Summable (fun i => ‖term i‖) ∧ HasSum term (L z) := by
  intro f L
  let w : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
    ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) N hn v.property⟩
  have low := harmonic_low_growth ν n w
  have h := harmonic_axis_strip_series ν M J σ E Φ outside act n unram N hn v hc rep
    (n+2) low
  refine ⟨h.1,h.2.1,fun z hz => ?_⟩
  have hs : max 1 (((n+2:ℕ):ℝ)+3/2-(n+1:ℕ)) < z.re := by
    push_cast
    exact max_lt_iff.mpr ⟨by linarith,by linarith⟩
  have hd := h.2.2 z hs
  exact ⟨hd.summable.norm,hd⟩

end QuadraticTwists.Hilbert.Hecke
