import HilbertAdjointDeletionDet
import HilbertAdjointDetStrip

/-! §29, lines 6736–6752. Supply the indexed norm comparison from
the full Rankin determinants and the same completed pole for all
choices of the vector. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset
open scoped Classical Topology
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_intrinsic_factors (E : Finset P) (a : P → ℂˣ)
    (D : P → ℂ → ℂ)
    (models : adjointDetModels E (fun w s => D w (adjointPrimePower w s))) :
    ∃ β : P × Fin 3 → ℂ, (∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) ∧ adjointTripleMatch E a β ∧
      (∀ w s, (if w ∈ E then (D w (adjointPrimePower w s))⁻¹
          else (1-adjointPrimePower w s)⁻¹ * adjointEulerFactor w (a w) s) =
          (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s) ∧
      ∀ w, (if w ∈ E then (1-(Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹) /
          D w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹
          else adjointEulerFactor w (a w) 1) = adjointTriple β w 1 := by
  have loc (w : P) (hw : w ∈ E) :
      ∃ b : Fin 3 → ℂ, (∀ i, ‖b i‖ ≤ 1) ∧
        ∀ β : P × Fin 3 → ℂ, (∀ i, β (w,i) = b i) → ∀ s : ℂ,
          (D w (adjointPrimePower w s))⁻¹ =
            (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s := by
    obtain ⟨I,ρ,N,g,hi,back,nil,temp,det⟩ := models w hw
    obtain ⟨b,bound,fac⟩ := adjoint_bounded_local w ρ N g hi nil back temp
    refine ⟨b,bound,fun β eq s => ?_⟩
    rw [show D w (adjointPrimePower w s) = _ from det s, fac β eq s]
  choose b bound fac using loc
  let β : P × Fin 3 → ℂ := fun j => if h : j.1 ∈ E then b j.1 h j.2
    else ![(a j.1 : ℂ)^2, ((a j.1 : ℂ)^2)⁻¹, 1] j.2
  have eq (w : P) (hw : w ∈ E) (i : Fin 3) : β (w,i) = b w hw i := by
    simp [β,hw]
  have hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1 := by
    rintro ⟨w,i⟩ hw
    rw [eq w hw]
    exact bound w hw i
  have ht : adjointTripleMatch E a β := by
    intro w hw
    exact ⟨Equiv.refl _, by simp [β,hw]⟩

  refine ⟨β,hb,ht,?_,?_⟩
  · intro w s
    by_cases hw : w ∈ E
    · rw [if_pos hw, fac w hw β (eq w hw) s]
    · rw [if_neg hw, adjoint_triple_good E ht w hw s]
  · intro w
    by_cases hw : w ∈ E
    · have hq : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      have nz : (1:ℂ) - (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹ ≠ 0 := by
        have h := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
        simpa using Complex.ofReal_ne_zero.mpr h.ne'
      have pw : adjointPrimePower w 1 = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹ := by
        simp [adjointPrimePower, Complex.cpow_neg]
      rw [if_pos hw, ← pw, div_eq_mul_inv, fac w hw β (eq w hw) 1,
        mul_inv_cancel_left₀ (pw.symm ▸ nz : (1:ℂ) - adjointPrimePower w 1 ≠ 0)]
    · rw [if_neg hw, adjoint_triple_good E ht w hw 1]

variable [IsTotallyReal F]
local notation "κ" => idealClassResidue F
variable (E : Finset (FinitePlace F))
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

theorem adjoint_intrinsic_norm
    (G : ∀ w : P, w ∉ E → AdjointGoodData w)
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (N : ∀ w : P, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (h : ℕ → V → ℕ) (α : ℕ → ι → P → ℂˣ)
    (η : Measure (TraceGroup F)) (m : V → Measure ℝˣ) (μ : ∀ w : P, Measure (fieldAt w)ˣ)
    (k : ℕ) (i : ι) (agree : ∀ w hw, adjointTraceSq (G w hw).α = adjointTraceSq (α k i w))
    (D : P → ℂ → ℂ)
    (models : adjointDetModels E (fun w z => D w (adjointPrimePower w z)))
    (L : ℂ → ℂ) (c : ℂ) (hm : MeromorphicAt L 1)
    (ho : hm.order = ((-1 : ℤ) : WithTop ℤ))
    (matchL : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      L z = Complex.exp (c*z) * ((∏' w : P, if w ∈ E then (D w (adjointPrimePower w z))⁻¹
          else (1-adjointPrimePower w z)⁻¹ * adjointEulerFactor w (adjointNormParam E G w) z) *
          (Complex.Gammaℝ z ^ Fintype.card V *
            adjointGammaFactor (fun v => 2*h k v-1+1) z))) :
    let r := limUnder (𝓝[≠] (1 : ℂ)) (fun z => (z-1)*L z) / Complex.exp c
    ∃ ρ : ℂ, Tendsto (fun z => (z-1) * (∏' w : P, if w ∈ E then (D w (adjointPrimePower w z))⁻¹
          else (1-adjointPrimePower w z)⁻¹ * adjointEulerFactor w (adjointNormParam E G w) z)) (𝓝[{z : ℂ | 1 < z.re}] 1) (𝓝 ρ) ∧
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
        (∏' w, adjointSelectedRatio w (Z w) (if w ∈ E then (1-(Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹) /
          D w (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)⁻¹
          else adjointEulerFactor w (adjointNormParam E G w) 1) (μ w))) →
    harmonicIndexedRay E ξ s N h α η κ m μ B U k i φ Z R := by

  obtain ⟨β,hb,ht,fac,localEq⟩ := adjoint_intrinsic_factors E (adjointNormParam E G) D models
  have product (z : ℂ) : (∏' w : P, if w ∈ E then (D w (adjointPrimePower w z))⁻¹
          else (1-adjointPrimePower w z)⁻¹ * adjointEulerFactor w (adjointNormParam E G w) z) =
      ∏' w : P, (1-adjointPrimePower w z)⁻¹ * adjointTriple β w z :=
    tprod_congr fun w => fac w z
  simp_rw [product] at matchL
  obtain ⟨r,lim,hr,pole⟩ := adjoint_simple_completed β (fun v => 2*h k v-1) hm ho c matchL
  simp only [lim.limUnder_eq]
  simp_rw [product, localEq]
  exact adjoint_common_completed E hb G ht ξ s N h α η m μ k i agree pole hr

end QuadraticTwists.Hilbert.Hecke
