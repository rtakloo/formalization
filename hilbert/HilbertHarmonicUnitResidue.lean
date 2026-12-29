import HilbertHarmonicHaarResidue
import HilbertHarmonicImageResidue

/-! §29, lines 6722–6739. Unit-shell version of the Michel–Venkatesh
identity in (2.2)–(2.5), Lemma 2.2.3, with the Rankin residue. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke

theorem harmonic_residue_scale (x c r t a b : ℂ) (hr : r ≠ 0) :
    2*x*t*a*b/(c*r^2) = 2*x/r/c * (r*(t/r)/r) * a * b := by
  rw [mul_div_cancel₀ _ hr]
  simp only [div_eq_mul_inv,mul_inv,inv_pow]
  ring

section Shell
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))

theorem harmonic_unit_product
    (μ ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure] [∀ w, (ν w).IsHaarMeasure]
    (hn : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w)
    (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (a : P → ℂ) (b : ℂ)
    (prod : HasProd (fun w : P => adjointSelectedRatio w (W w) (a w) (ν w)) b) :
    (∏' w : P, adjointSelectedRatio w (W w) (a w) (μ w)) =
      (↑((Real.sqrt (absDiscWW F))⁻¹) : ℂ) * b :=
  harmonic_scale_prod (F:=F) (fun w : P => adjointSelectedRatio w (W w) (a w) (ν w))
    (fun w : P => adjointSelectedRatio w (W w) (a w) (μ w)) b prod
    (fun w => harmonic_shell_ratio w (μ w) (ν w) (hn w) (hm w) (W w) (a w))
end Shell

open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F



section Norm
local notation "V" => InfinitePlace F
local notation "Γ" => MonoidHom.range (diagonalPGL F)
local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
  (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
  (H : ℕ → InfinitePlace F → ℕ) (α : ℕ → ι → FinitePlace F → ℂˣ)
  (η₁ : Measure (TraceGroup F))
  (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
  (m : InfinitePlace F → Measure ℝˣ) (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
  (k : ℕ) (i : ι) (pol : FinitePlace F → ℂ → ℂ) (f Z : ℂ → ℂ)


local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "C₀" => idealClassResidue F
variable (R : ℂ → ℂ) (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [η₁.IsHaarMeasure]

def harmonicUnitMV : Prop :=
  ∀ (φ : TraceQuotient F → ℂ) (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
    (Y : V → RealPGL → ℂ),
    Continuous φ → (∃ g : Q i, ⇑g.val =ᵐ[traceVolume (finitePGLHaar F) η] φ) →
    (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) ≠ 0 →
    (∀ᶠ w in cofinite, MixedSphericalTable w (W w) (α k i w)) →
    (∀ z : TraceGroup F,
      (∫ x in s, conj (ψ x) * φ (leftProjection Γ (axisUnipotent x * z)) ∂ξ) =
        (∏ᶠ w, W w (z.1 w)) * ∏ v, Y v (z.2 v)) →
    ∃ b : ℂ, HasProd (fun w : P => adjointSelectedRatio w (W w)
        (harmonicMVFactor E α k i pol w) (ν w)) b ∧
      (↑(∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) : ℂ) =
        2 * ↑(adjointCompleteTwo F) * harmonicPoleValue R *
        (∏ v, (↑(∫ y : ℝˣ, ‖Y v (mellinDiag y.val y.ne_zero)‖^2 ∂mixedRealUnitsMeasure) : ℂ) /
          ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ))))) * b /
        (↑(Measure.haarScalarFactor η₁ η₀ : ℝ) * harmonicPoleValue Z ^ 2)

variable [∀ v, (m v).IsHaarMeasure] [∀ w, (μ w).IsHaarMeasure] [∀ w, (ν w).IsHaarMeasure]

theorem harmonic_unit_residue
    (hn : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w)
    (arch : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (mz : MeromorphicAt Z 1) (pz : mz.order = ((-1:ℤ) : WithTop ℤ))
    (zeta : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      Z z = ttDeletedZeta (F:=F) ∅ z * Complex.Gammaℝ z ^ Fintype.card V)
    (raw : harmonicUnitMV E η ξ s H α η₁ Q k i pol Z R ν) :
    harmonicResidueMV E η ξ s H α η₁ Q m μ k i pol Z R := by
  intro φ W Y cont rep nz tail fac
  rw [adjoint_haar_domain η₀ η₁ (leftDomain Γ) (fun z => φ (leftProjection Γ z))] at nz
  obtain ⟨b,prod,eq⟩ := raw φ W Y cont rep (right_ne_zero_of_mul nz) tail fac
  have hz : harmonicPoleValue Z = (C₀ : ℂ) := harmonic_zeta_normalization Z mz pz zeta
  have hk : (C₀ : ℂ) ≠ 0 := by exact_mod_cast (ideal_class_count_normalized F).2.2.1.ne'
  rw [hz,harmonic_residue_scale _ _ _ _ _ _ hk] at eq
  have h := harmonic_measured_constant m η₀ η₁ arch
    (fun v y => Y v (mellinDiag y.val y.ne_zero))
    (fun v => (Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ))))
    (harmonicPoleValue R / ↑C₀) b (leftDomain Γ) (fun z => φ (leftProjection Γ z)) (by
      simp only [adjointMVConstant,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
      exact eq)
  have finite := harmonic_unit_product μ ν hn hm W (harmonicMVFactor E α k i pol) b prod
  rw [(adjoint_complete_two F).2,← finite] at h
  rw [hz,harmonic_zeta_normalization Z mz pz zeta]
  exact h

end Norm
end QuadraticTwists.Hilbert.Hecke
