import HilbertHarmonicRankinFactorization
import HilbertHarmonicSingleNorm
import HilbertHarmonicWhittakerUniqueness

/-! §29, 6722–6739. Compute the quotient on the right germ before
using the Michel–Venkatesh law for genuine Whittaker factors. -/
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
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F


omit [Countable F] in
theorem harmonic_right_quotient (H : InfinitePlace F → ℕ) (hh : ∀ v, 2 ≤ H v)
    (R g : ℂ → ℂ) (dg : DifferentiableAt ℂ g 1)
    (mr : MeromorphicAt R 1) (pr : mr.order = ((-1:ℤ) : WithTop ℤ))
    (fact : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      R z = adjointCompleteZeta F z * (adjointGammaFactor (fun v => 2*H v) z * g z)) :
    harmonicRankinQuotient R (harmonicCompletedGerm F) 1 =
      g 1 * adjointGammaFactor (fun v => 2*H v) 1 ∧ g 1 ≠ 0 := by
  let Z := harmonicCompletedGerm F
  obtain ⟨mz,pole,zeta⟩ := harmonic_completed_germ F
  obtain ⟨hol,nz,eq⟩ := harmonic_quotient_regular R Z mr pr mz pole
  have path : Tendsto (fun t : ℝ => 1 + (t : ℂ)) (𝓝[>] 0) (𝓝[{z : ℂ | 1 < z.re}] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (show ContinuousAt (fun t : ℝ => 1 + (t : ℂ)) 0 by
        fun_prop).continuousWithinAt (s:=Set.Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    simp [ht]
  have sub : 𝓝[{z : ℂ | 1 < z.re}] 1 ≤ 𝓝[≠] (1 : ℂ) :=
    nhdsWithin_mono _ (fun z hz => show z ≠ 1 from fun e => by
      change 1 < z.re at hz
      simp [e] at hz)
  have arch : ContinuousAt (adjointGammaFactor (fun v => 2*H v)) 1 := by
    have wt : (fun v => 2*H v - 1 + 1) = (fun v => 2*H v) := by
      funext v
      have := hh v
      omega
    rw [← wt]
    exact (adjoint_arch_pole (fun v => 2*H v-1)).1
  have val : harmonicRankinQuotient R Z 1 = g 1 * adjointGammaFactor (fun v => 2*H v) 1 := by
    apply tendsto_nhds_unique (hol.continuousAt.continuousWithinAt.tendsto.comp path)
    apply ((dg.continuousAt.mul arch).continuousWithinAt.tendsto.comp path).congr'
    have agree : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        g z * adjointGammaFactor (fun v => 2*H v) z = harmonicRankinQuotient R Z z := by
      filter_upwards [eq.filter_mono sub,zeta,fact] with z he hz hr
      apply mul_right_cancel₀ he.1
      rw [he.2,hr]
      unfold Z
      rw [hz]
      unfold adjointCompleteZeta
      ring
    exact path.eventually agree
  exact ⟨val,(mul_ne_zero_iff.mp (val ▸ nz : g 1 * adjointGammaFactor (fun v => 2*H v) 1 ≠ 0)).1⟩

omit [Countable F] [IsTotallyReal F] in
/-- Nonvanishing of a product of local norm integrals supplies a common
evaluation point of the finite and archimedean Whittaker factors. -/
theorem harmonic_norm_evaluation (E : Finset (FinitePlace F))
    (α : ℕ → ι → FinitePlace F → ℂˣ) (k : ℕ) (i : ι)
    (pol : FinitePlace F → ℂ → ℂ)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (unit : ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1)
    (U : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (Z : InfinitePlace F → RealPGL → ℂ)
    (tail : ∀ᶠ w in cofinite, MixedSphericalTable w (U w) (α k i w))
    (B : InfinitePlace F → ℂ)
    (arch : (∏ v, (↑(∫ y : ℝˣ, ‖Z v (mellinDiag y.val y.ne_zero)‖^2
        ∂mixedRealUnitsMeasure) : ℂ) / B v) ≠ 0)
    (fin : (∏' w, adjointSelectedRatio w (U w) (harmonicMVFactor E α k i pol w) (ν w)) ≠ 0) :
    ∃ z : TraceGroup F, (∏ᶠ w, U w (z.1 w)) * (∏ v, Z v (z.2 v)) ≠ 0 := by
  have one : ∀ᶠ w in cofinite, (1 : FinitePGL F) w ∈ unitAt w := (1 : FinitePGL F).2
  let bad := Filter.eventually_cofinite.mp (tail.and one)
  let T := E ∪ bad.toFinset
  have good (w : P) (hw : w ∉ T) :
      MixedSphericalTable w (U w) (α k i w) ∧ (1 : FinitePGL F) w ∈ unitAt w :=
    Classical.byContradiction fun h => hw (mem_union_right _ (bad.mem_toFinset.mpr h))
  have tab := fun w hw => (good w hw).1
  rw [(harmonic_spherical_product E α k i pol ν mass unit U T subset_union_left tab).tprod_eq] at fin
  have evalFin (w : P) : ∃ a : LocalPGL (fieldAt w),
      (w ∈ T → U w a ≠ 0) ∧ (w ∉ T → a ∈ unitAt w) := by
    by_cases hw : w ∈ T
    · have h : ∃ a, U w a ≠ 0 := by
        by_contra! zero
        apply prod_ne_zero_iff.mp fin w hw
        simp [adjointSelectedRatio,zero]
      obtain ⟨a,ha⟩ := h
      exact ⟨a,fun _ => ha,fun hn => (hn hw).elim⟩
    exact ⟨(1 : FinitePGL F) w,fun h => (hw h).elim,fun _ => (good w hw).2⟩
  have evalArch (v : InfinitePlace F) : ∃ b, Z v b ≠ 0 := by
    by_contra! zero
    apply prod_ne_zero_iff.mp arch v (mem_univ v)
    simp [zero]
  choose a ha using evalFin
  choose b hb using evalArch
  have ht : ∀ᶠ w in cofinite, a w ∈ unitAt w := by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with w hw
    exact (ha w).2 hw
  let x : FinitePGL F := ⟨a,ht⟩
  refine ⟨(x,b),?_⟩
  change (∏ᶠ w, U w (x w)) * (∏ v, Z v (b v)) ≠ 0
  rw [harmonic_finite_whittaker T U (α k i) tab x (fun w hw => (ha w).2 hw)]
  exact mul_ne_zero (prod_ne_zero_iff.mpr (fun w hw => (ha w).1 hw))
    (prod_ne_zero_iff.mpr (fun v _ => hb v))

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
  (k : ℕ) (i : ι) (pol : FinitePlace F → ℂ → ℂ)
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "C₀" => idealClassResidue F

def harmonicGenuineLaw (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (Λ : ℂ) : Prop :=
  ∃ genuine : (TraceQuotient F → ℂ) → (∀ w : P, LocalPGL (fieldAt w) → ℂ) →
      (V → RealPGL → ℂ) → Prop,
    (∀ (φ : TraceQuotient F → ℂ) (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
      (Y : V → RealPGL → ℂ),
      Continuous φ → (∃ g : Q i, ⇑g.val =ᵐ[traceVolume (finitePGLHaar F) η] φ) →
      (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) ≠ 0 →
      (∀ᶠ w in cofinite, MixedSphericalTable w (W w) (α k i w)) →
      (∀ z : TraceGroup F,
        (∫ x in s, conj (ψ x) * φ (leftProjection Γ (axisUnipotent x * z)) ∂ξ) =
          (∏ᶠ w, W w (z.1 w)) * ∏ v, Y v (z.2 v)) →
      ∃ U Z, genuine φ U Z ∧ (∀ᶠ w in cofinite, MixedSphericalTable w (U w) (α k i w)) ∧
        (∀ z : TraceGroup F,
          (∫ x in s, conj (ψ x) * φ (leftProjection Γ (axisUnipotent x * z)) ∂ξ) =
            (∏ᶠ w, U w (z.1 w)) * ∏ v, Z v (z.2 v))) ∧
    (∀ φ U Z, genuine φ U Z →
      (↑(∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₁) : ℂ) =
        2 * ↑(adjointCompleteTwo F) * Λ *
        (∏ v, (↑(∫ y : ℝˣ, ‖Z v (mellinDiag y.val y.ne_zero)‖^2 ∂mixedRealUnitsMeasure) : ℂ) /
          ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ))))) *
        (∏' w, adjointSelectedRatio w (U w) (harmonicMVFactor E α k i pol w) (ν w)) /
        (C₀ : ℂ))

end Norm

variable (E : Finset (FinitePlace F))
    (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
variable (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))

theorem harmonic_right_norm
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (k : ℕ) (i : ι) (tw : ι → ι) (pol : FinitePlace F → ℂ → ℂ)
    (R : ℂ → ℂ) (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hh : ∀ v, 2 ≤ H k v)
    (g : ℂ → ℂ) (dg : DifferentiableAt ℂ g 1)
    (rankin : (∃ mr : MeromorphicAt R 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R z = adjointCompleteZeta F z * (adjointGammaFactor (fun v => 2*H k v) z * g z)))
    (law : harmonicGenuineLaw E η ξ s H α₀ η₁ Q k (tw i) pol ν
      (g 1 * adjointGammaFactor (fun v => 2*H k v) 1)) :
    harmonicSingleMV E η ξ s H α₀ η₁ Q k (tw i) pol R ν := by
  obtain ⟨⟨mr,pr⟩,fact⟩ := rankin
  obtain ⟨genuine,expand,norm⟩ := law
  have val := (harmonic_right_quotient (H k) hh R g dg mr pr fact).1
  have unit : ∀ w ∉ E, ‖(α₀ k (tw i) w : ℂ)‖ = 1 :=
    fun w _ => harmonic_class_alpha_norm w (L w) (D w) (x w (tw i))
  refine harmonic_genuine_single E η ξ s H α₀ η₁ Q k (tw i) pol R ν mass
    unit _ mr pr val genuine ?_ norm
  intro φ W Y cont rep nz tail fac
  obtain ⟨U,Z,hg,tu,gu⟩ := expand φ W Y cont rep nz tail fac
  refine ⟨U,Z,hg,tu,gu,?_⟩
  have rhs := (norm φ U Z hg).symm.trans_ne (Complex.ofReal_ne_zero.mpr nz)
  have clearDiv {a b : ℂ} (h : a / b ≠ 0) : a ≠ 0 := fun ha => h (by rw [ha,zero_div])
  have numerator := clearDiv rhs
  obtain ⟨left,fin⟩ := mul_ne_zero_iff.mp numerator
  have arch := (mul_ne_zero_iff.mp left).2
  exact harmonic_norm_evaluation E α₀ k (tw i) pol ν mass unit U Z tu
    (fun v => (Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
      (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ)))) arch fin

end QuadraticTwists.Hilbert.Hecke
