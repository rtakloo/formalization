import HilbertAdjointRayBoundary

/-! §29, lines 6736–6740. Remove the gamma factors from the simple pole
of Rankin–Selberg in the local-product completion (no conductor power).
The same residue supplies the adjoint value for every selected vector
in an indexed summand, including both endpoints. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_arch_cont {z : ℂ} (hz : Complex.Gammaℝ z ≠ 0) :
    ContinuousAt Complex.Gammaℝ z := by
  have hi := Complex.differentiable_Gammaℝ_inv.continuous.continuousAt (x:=z)
  simpa only [inv_inv] using hi.inv₀ (inv_ne_zero hz)

theorem adjoint_arch_pole (n : InfinitePlace F → ℕ) :
    ContinuousAt (adjointGammaFactor (fun v => n v + 1)) 1 ∧
      adjointGammaFactor (fun v => n v + 1) 1 ≠ 0 := by
  constructor
  · unfold adjointGammaFactor
    unfold ContinuousAt
    apply tendsto_finset_prod
    intro v _
    have h : Complex.Gammaℝ (1+1) * Complex.Gammaℂ (1+↑(n v+1:ℕ)-1) ≠ 0 := by
      rw [adjoint_real_at_one]
      exact Complex.ofReal_ne_zero.mpr (adjoint_real_at_one_pos _).ne'
    rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one] at h
    simp only [ne_eq,mul_eq_zero,not_or] at h
    simp_rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
    exact ((adjoint_arch_cont h.1).comp (x:= (1:ℂ)) (f := fun s : ℂ => s+1) (by fun_prop)).mul
      (((adjoint_arch_cont h.2.1).comp (x:= (1:ℂ)) (f := fun s : ℂ => s+(↑(n v+1:ℕ):ℂ)-1) (by fun_prop)).mul
      ((adjoint_arch_cont h.2.2).comp (x:= (1:ℂ)) (f := fun s : ℂ => s+(↑(n v+1:ℕ):ℂ)-1+1) (by fun_prop)))
  · rw [adjoint_gamma_product_one]
    exact Complex.ofReal_ne_zero.mpr (prod_pos fun _ _ => adjoint_real_at_one_pos _).ne'

variable {β : FinitePlace F × Fin 3 → ℂ}
theorem adjoint_extract_rankin (n : InfinitePlace F → ℕ) {r : ℂ}
    (pole : Tendsto (fun s => adjointRankinRegular (F:=F) β s *
        (Complex.Gammaℝ s ^ Fintype.card (InfinitePlace F) *
          adjointGammaFactor (fun v => n v + 1) s))
        (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 r)) (hr : r ≠ 0) :
    ∃ ρ : ℂ, Tendsto (adjointRankinRegular (F:=F) β) (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 ρ) ∧
      ρ ≠ 0 ∧ ρ * adjointGammaFactor (fun v => n v + 1) 1 = r := by
  obtain ⟨c,h⟩ := adjoint_arch_pole n
  have cg := adjoint_arch_cont (z:=1) (by simp)
  have t := ((cg.pow (Fintype.card (InfinitePlace F))).mul c).continuousWithinAt
    (s := {s : ℂ | 1 < s.re}) |>.tendsto
  simp only [Complex.Gammaℝ_one,one_pow,one_mul] at t
  refine ⟨_,?_,div_ne_zero hr h,div_mul_cancel₀ _ h⟩
  refine (pole.div t h).congr' ?_
  filter_upwards [t.eventually_ne h] with s hs
  exact mul_div_cancel_right₀ _ hs

variable [IsTotallyReal F]
local notation "κ" => idealClassResidue F
variable (E : Finset (FinitePlace F)) (hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1)
open MeasureTheory
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  adelicMeas adelicBorel finiteGroupTop
  realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupHausdorff finiteGroupCompact finiteGroupCountable
  finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  traceQuotientHausdorff traceQuotientOpens traceVolume_finite traceVolume_openPos
local notation "Γ" => MonoidHom.range (diagonalPGL F)
local notation "V" => InfinitePlace F
variable [Countable F] {ι : Type}

include hb in
theorem adjoint_common_completed
    (G : ∀ w : P, w ∉ E → AdjointGoodData w)
    (matchG : adjointTripleMatch E (adjointNormParam E G) β)
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (N : ∀ w : P, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (h : ℕ → V → ℕ) (α : ℕ → ι → P → ℂˣ)
    (η : Measure (TraceGroup F)) (m : V → Measure ℝˣ) (μ : ∀ w : P, Measure (fieldAt w)ˣ)
    (k : ℕ) (i : ι) (agree : ∀ w hw, adjointTraceSq (G w hw).α = adjointTraceSq (α k i w))
    {r : ℂ} (pole : Tendsto (fun z => adjointRankinRegular (F:=F) β z *
        (Complex.Gammaℝ z ^ Fintype.card V *
          adjointGammaFactor (fun v => 2*h k v-1+1) z))
        (𝓝[{z : ℂ | 1 < z.re}] 1) (𝓝 r)) (hr : r ≠ 0) :
    ∃ ρ : ℂ, Tendsto (adjointRankinRegular (F:=F) β) (𝓝[{z : ℂ | 1 < z.re}] 1) (𝓝 ρ) ∧
      ρ ≠ 0 ∧ ρ * adjointGammaFactor (fun v => 2*h k v-1+1) 1 = r ∧
    ∀
    (B : ∀ w, SpectralTest (N w).D (N w).h) (U : Finset P)
    (φ : TraceQuotient F → ℂ) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ)
    (v₀ : V),
      (let T := fun w (_ : w ∈ U) => { N w with B := B w }
      (↑(∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η) : ℂ) =
        2 * adjointCompleteZeta F 2 * ↑(Real.sqrt (absDiscWW F)) / ↑κ *
        (r / ↑κ) *
        (∏ v, (↑(∫ y : ℝˣ, ‖(if v = v₀ then ttLineCoefficient U T ξ s φ else 1) *
            R v (mellinDiag y.val y.ne_zero)‖^2 ∂m v) : ℂ) /
          ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ (1+1) * Complex.Gammaℂ (1+↑(2*h k v-1+1:ℕ)-1)))) *
        (∏' w, adjointSelectedRatio w (Z w) (adjointTriple β w 1) (μ w))) →
    harmonicIndexedRay E ξ s N h α η κ m μ B U k i φ Z R := by
  obtain ⟨ρ,lim,hn,e⟩ := adjoint_extract_rankin (fun v => 2*h k v-1) pole hr
  refine ⟨ρ,lim,hn,e,?_⟩
  intro B U φ Z R v₀ mv
  apply adjoint_indexed_rankin E hb G matchG lim hn ξ s N h α η m μ B U k i φ Z R v₀ agree
  rw [div_mul_eq_mul_div ρ,e]
  exact mv

end QuadraticTwists.Hilbert.Hecke
