import HilbertHarmonicGaussNormalize

/-! §22, lines 5100–5107. Real translations preserve the height,
so the finite Gauss sum inherits the analytic inputs for normalization.
The level condition is imposed only before taking the translates. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Set Complex Filter
open scoped Classical Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
local notation "I∞" => comap Complex.im atTop
variable {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (n : ℕ)
  (φ : TraceQuotient ℚ → ℂ)
local notation "f" => harmonicUpperAxis n φ
local notation "g" => harmonicUpperAxis n (harmonicFiniteGauss χ φ)

theorem harmonic_gauss_lift_total (z : ℂ) :
    g z = ∑ j : ZMod d, χ j * f (z + (j.val:ℂ)/d) := by
  by_cases hz : 0 < z.im
  · exact harmonic_finite_gauss_lift χ n φ z hz
  have zero (ψ : TraceQuotient ℚ → ℂ) (w : ℂ) (hw : w.im = z.im) :
      harmonicUpperAxis n ψ w = 0 := by
    simp [harmonicUpperAxis, hw, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hz)]
  rw [zero _ z rfl]
  symm
  apply Finset.sum_eq_zero
  intro j _
  generalize j.val = k
  rw [zero _ _ (by simp [Complex.div_im]),mul_zero]

theorem harmonic_gauss_analytic
    (per : Function.Periodic f 1) (hol : DifferentiableOn ℂ f {z | 0 < z.im})
    (hc : ZeroAtFilter I∞ f) :
    Function.Periodic g 1 ∧ DifferentiableOn ℂ g {z | 0 < z.im} ∧ ZeroAtFilter I∞ g := by
  let b := fun j : ZMod d => (j.val:ℂ)/d
  have hi (z : ℂ) (j : ZMod d) : (z + b j).im = z.im := by
    unfold b
    generalize j.val = k
    simp [Complex.div_im]
  have he : g = fun z => ∑ j : ZMod d, χ j * f (z + b j) :=
    funext (harmonic_gauss_lift_total χ n φ)
  rw [he]
  refine ⟨?_,?_,?_⟩
  · intro z
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_right_comm z 1, per]
  · apply DifferentiableOn.sum
    intro j _
    apply DifferentiableOn.const_mul
    exact hol.comp ((differentiable_id.add_const (b j)).differentiableOn)
      (fun z hz => show 0 < (z + b j).im from (hi z j).symm ▸ (show 0 < z.im from hz))
  · have h (j : ZMod d) : Tendsto (fun z => χ j * f (z + b j)) I∞ (𝓝 0) := by
      have ht : Tendsto (fun z : ℂ => z + b j) I∞ I∞ := by
        rw [tendsto_comap_iff]
        simp only [Function.comp_def, hi]
        exact tendsto_comap
      unfold ZeroAtFilter at hc
      simpa only [Function.comp_def,mul_zero] using (hc.comp ht).const_mul (χ j)
    unfold ZeroAtFilter
    simpa using tendsto_finset_sum Finset.univ (fun j _ => h j)

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
  (v : harmonicFiniteSmooth ν (fun _ => 2*n+1))
local notation "r" => harmonicRealization ν (fun _ => 2*n+1) v
local notation "u" => harmonicUpperAxis n r
local notation "t" => harmonicUpperAxis n (harmonicFiniteGauss χ r)

theorem harmonic_gauss_level_normalize (N : Ideal (𝓞 ℚ))
    (hv : v.val ∈ KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) (hf : harmonicAxisPositive u 1 ≠ 0) :
    harmonicAxisPositive t 1 = gaussSum χ ZMod.stdAddChar * harmonicAxisPositive u 1 ∧
    harmonicAxisPositive t 1 ≠ 0 ∧
    ∀ m : ℕ, 0 < m → harmonicAxisPositive t m / harmonicAxisPositive t 1 =
      χ m * (harmonicAxisPositive u m / harmonicAxisPositive u 1) := by
  have per := harmonic_axis_period n r N
    ((harmonic_realization_level ν (fun _ => 2*n+1) N v).mp hv)
  have hol := harmonic_upper_hol n r (harmonic_realization_point ν (fun _ => 2*n+1) v)
  have hc := harmonic_strip_zero _ per (harmonic_upper_strip ν n v)
  obtain ⟨pg,hg,cg⟩ := harmonic_gauss_analytic χ n r per hol hc
  exact harmonic_gauss_normalize hp hq per hol hc pg hg cg hf

end QuadraticTwists.Hilbert.Hecke
