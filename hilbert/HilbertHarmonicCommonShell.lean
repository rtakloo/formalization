import HilbertHarmonicShellComparison
import HilbertHarmonicSatakeSpan

/-! §§22,24, lines 5166–5169 and 5516–5519. A single element of the
spanning family matches all spherical moments in the summand of a
packet shell, even when the moment vector changes with the place. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
  (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
  (n : InfinitePlace F → ℕ)
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "U" => traceRight (finitePGLHaar F) ν

variable {ι : Type} {E : Finset (FinitePlace F)} {τ : ∀ j : FinitePlace F, fieldAt j → ℂ}
    {T : ∀ j ∈ E, TracePlace j (τ j) (localExponent (differentIdeal ℤ (𝓞 F)) j)}
    {component : ∀ j (hj : j ∈ E), ι → (T j hj).D.Ω} {l : Finset ι}
    {S : Set (Ideal (𝓞 F))} {K : ℝ} {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    (P : PacketModel E τ T component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ T component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν)
    (bad : ∀ j ∈ E, j.maximalIdeal.asIdeal ∈ S)
    (low : ∀ i u, P.fixedVector A i u ∈ harmonicLevelSum ν n)
local notation "N" => wwLevelIdeal E A.R
local notation "vec" => P.shellIn A he bad low

local notation "V" => KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E A.R)

theorem harmonic_common_shell [FiniteDimensional ℂ (V)]
    {I : Type} (u : I → H) (α : I → FinitePlace F → ℂˣ)
    (spanLevel : V = Submodule.span ℂ (Set.range u))
    (tempered : ∀ a, ∀ w ∉ E, ‖(α a w:ℂ)‖ = 1)
    (action : ∀ a, ∀ w ∉ E, harmonicDegreeOne w ν (u a) =
      ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ) *
        ((α a w:ℂ)+(α a w:ℂ)⁻¹)) • u a)
    (i : ι) (hi : i ∈ l)
    (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (mem : (vec i).val ∈ Q) :
    ∃ a, ⟪u a,(vec i).val⟫_ℂ ≠ 0 ∧
      ∀ w ∉ E, ∀ (L : TracePlace w (mixedTraceChar w)
        (localExponent (differentIdeal ℤ (𝓞 F)) w)) (D : MixedFamily w L),
      harmonicCircleCoverage w L D → ∀ β : ℂˣ,
      (∃ z ∈ Q, z ∈ harmonicUnitSpace w ν ∧ z ≠ 0 ∧
        ⟪z,harmonicDegreeOne w ν z⟫_ℂ =
          (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ) *
            ((β:ℂ)+(β:ℂ)⁻¹) * ⟪z,z⟫_ℂ) →
      ‖(β:ℂ)‖ = 1 ∧ (β = α a w ∨ β = (α a w)⁻¹) := by
  have hv : (vec i).val ∈ V :=
    (harmonic_level_sum_eq ν n _ (wwLevelIdeal_ne E A.R)).le (vec i).property
  have hn : (vec i).val ≠ 0 := by
    intro h
    have hu := packetShell_unit P A he bad low i hi
    rw [h,inner_zero_left] at hu
    exact zero_ne_one hu
  obtain ⟨a,ha,matchAll⟩ := harmonic_span_satake ν n A u α spanLevel tempered action _ hv hn
  refine ⟨a,ha,?_⟩
  intro w hw L D coverage β moment
  have bound : harmonicLevelBound w ν n N Q := by
    intro z hz _ _ nz c eig
    obtain ⟨_,_,h⟩ := harmonic_span_satake ν n A u α spanLevel tempered action z hz nz
    exact (h w hw c eig).2
  obtain ⟨hu,eig⟩ := harmonic_shell_comparison w ν n P A he bad low i hi hw Q hq irr mem
    L D coverage bound β moment
  have eq := (matchAll w hw _ eig).1
  have hp : 0 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  rw [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'),
      ← ww_unitary_trace β hu] at eq
  exact ⟨hu,harmonic_reciprocal_trace _ _ eq.symm⟩

end QuadraticTwists.Hilbert.Hecke
