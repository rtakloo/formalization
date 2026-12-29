import HilbertHarmonicUnitResidue

/-! §29, lines 6722–6739. Reduce the product in the norm identity of
Michel–Venkatesh (2.2)–(2.5), Lemma 2.2.3 to the actual exceptional places. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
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

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_spherical_ratio (w : P) (hw : w ∉ E)
    (W : LocalPGL (fieldAt w) → ℂ)
    (ha : ‖(α k i w : ℂ)‖ = 1)
    (table : MixedSphericalTable w W (α k i w))
    (u : Measure (fieldAt w)ˣ) [u.IsHaarMeasure]
    (mass : u (Units.val ⁻¹' unitShell w) = 1) :
    adjointSelectedRatio w W (harmonicMVFactor E α k i pol w) u = 1 := by
  obtain ⟨G,hG⟩ := adjoint_selected_good w W (α k i w) ha table u mass
  let J : AdjointGoodData w := { G with ν := u, haar := inferInstance, mass := mass }
  have he : J.α = α k i w := hG
  have diag := adjoint_selected_diagonal w W J (he.symm ▸ table)
  have h := adjoint_good_ratio w J
  have meas : J.ν = u := rfl
  simp only [adjointGoodRatio,meas,he,mul_inv,inv_pow,Complex.ofReal_natCast] at h
  simp only [adjointSelectedRatio,harmonicMVFactor,if_neg hw,diag,adjointZetaOne,
    adjointZetaTwo,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_pow,inv_pow,Complex.ofReal_natCast]
  refine Eq.trans ?_ h
  congr 3
  ac_rfl

variable [∀ w, (ν w).IsHaarMeasure]

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_spherical_product
    (hn : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (unit : ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1)
    (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
    (T : Finset P) (sub : E ⊆ T)
    (table : ∀ w ∉ T, MixedSphericalTable w (W w) (α k i w)) :
    HasProd (fun w : P => adjointSelectedRatio w (W w) (harmonicMVFactor E α k i pol w) (ν w))
      (∏ w ∈ T, adjointSelectedRatio w (W w) (harmonicMVFactor E α k i pol w) (ν w)) := by
  apply hasProd_prod_of_ne_finset_one
  intro w hw
  exact harmonic_spherical_ratio E α k i pol w (mt (@sub w) hw) (W w)
    (unit w (mt (@sub w) hw)) (table w hw) (ν w) (hn w)

def harmonicFiniteMV : Prop :=
  ∀ (φ : TraceQuotient F → ℂ) (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
    (Y : V → RealPGL → ℂ),
    Continuous φ → (∃ g : Q i, ⇑g.val =ᵐ[traceVolume (finitePGLHaar F) η] φ) →
    (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) ≠ 0 →
    ∀ T : Finset P, E ⊆ T → (∀ w ∉ T, MixedSphericalTable w (W w) (α k i w)) →
    (∀ z : TraceGroup F,
      (∫ x in s, conj (ψ x) * φ (leftProjection Γ (axisUnipotent x * z)) ∂ξ) =
        (∏ᶠ w, W w (z.1 w)) * ∏ v, Y v (z.2 v)) →
      (↑(∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) : ℂ) =
        2 * ↑(adjointCompleteTwo F) * harmonicPoleValue R *
        (∏ v, (↑(∫ y : ℝˣ, ‖Y v (mellinDiag y.val y.ne_zero)‖^2 ∂mixedRealUnitsMeasure) : ℂ) /
          ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ))))) *
        (∏ w ∈ T, adjointSelectedRatio w (W w) (harmonicMVFactor E α k i pol w) (ν w)) /
        (↑(Measure.haarScalarFactor η₁ η₀ : ℝ) * harmonicPoleValue Z ^ 2)

theorem harmonic_finite_unit
    (hn : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (unit : ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1)
    (raw : harmonicFiniteMV E η ξ s H α η₁ Q k i pol Z R ν) :
    harmonicUnitMV E η ξ s H α η₁ Q k i pol Z R ν := by
  intro φ W Y cont rep nz tail fac
  have h := Filter.eventually_cofinite.mp tail
  let T := E ∪ h.toFinset
  have sub : E ⊆ T := subset_union_left
  have table (w) (hw : w ∉ T) : MixedSphericalTable w (W w) (α k i w) := by
    by_contra he
    exact hw (mem_union_right _ (h.mem_toFinset.mpr he))
  exact ⟨_,harmonic_spherical_product E α k i pol ν hn unit W T sub table,
    raw φ W Y cont rep nz T sub table fac⟩

variable [∀ v, (m v).IsHaarMeasure] [∀ w, (μ w).IsHaarMeasure]

theorem harmonic_finite_residue
    (hn : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w)
    (arch : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (mz : MeromorphicAt Z 1) (pz : mz.order = ((-1:ℤ) : WithTop ℤ))
    (zeta : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      Z z = ttDeletedZeta (F:=F) ∅ z * Complex.Gammaℝ z ^ Fintype.card V)
    (unit : ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1)
    (raw : harmonicFiniteMV E η ξ s H α η₁ Q k i pol Z R ν) :
    harmonicResidueMV E η ξ s H α η₁ Q m μ k i pol Z R := by
  exact harmonic_unit_residue E η ξ s H α η₁ Q m μ k i pol Z R ν hn hm arch mz pz zeta
    (harmonic_finite_unit E η ξ s H α η₁ Q k i pol Z R ν hn unit raw)

end Norm
end QuadraticTwists.Hilbert.Hecke
