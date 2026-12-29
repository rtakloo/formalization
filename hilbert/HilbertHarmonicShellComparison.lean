import HilbertHarmonicAuxiliaryMatch
import HilbertWhittakerPacket
import HilbertHarmonicLevelSum

/-! §24, lines 5519–5520. A single diagonal moment in an irreducible
summand determines the prescribed reciprocal pair and the action on
the actual packet shell, even beyond the finite Hecke window. -/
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
  (w : FinitePlace F) (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
  (n : InfinitePlace F → ℕ) (B : Ideal (𝓞 F))
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "U" => traceRight (finitePGLHaar F) ν
local notation "V" => KLFixed ν (harmonicArchSpace ν n) B
local notation "M" => harmonicUnitSpace w ν
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "L₀" => TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w)

/-- One moment may be measured on a different spherical vector.
The independently supplied root need not be assumed unitary. -/
theorem harmonic_moment_pair [FiniteDimensional ℂ (V)]
    (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (v : H) (hv : v ∈ V) (hvq : v ∈ Q) (hne : v ≠ 0)
    (L : L₀) (D : MixedFamily w L) (coverage : harmonicCircleCoverage w L D)
    (bound : harmonicLevelBound w ν n B Q)
    (β : ℂˣ) (z : H) (hz : z ∈ Q) (fz : z ∈ M) (nz : z ≠ 0)
    (moment : ⟪z,harmonicDegreeOne w ν z⟫_ℂ =
      (Real.sqrt q:ℂ) * ((β:ℂ)+(β:ℂ)⁻¹) * ⟪z,z⟫_ℂ) :
    ‖(β:ℂ)‖ = 1 ∧
    (∃ (α : ℂˣ) (σ : L.D.Ω), ‖(α:ℂ)‖ = 1 ∧ (β = α ∨ β = α⁻¹) ∧
      (D.label σ).1 = 0 ∧
      (D.family.table σ).table.b = ((β:ℂ)+(β:ℂ)⁻¹) * (Real.sqrt q:ℂ)⁻¹) ∧
    ∀ t ∈ Q, t ∈ M → harmonicDegreeOne w ν t =
      ((Real.sqrt q:ℂ) * ((2*(β:ℂ).re:ℝ):ℂ)) • t := by
  obtain ⟨α,σ,ha,hs,hb,all,test⟩ := harmonic_auxiliary_scalar w ν n B Q hq irr v hv hvq
    hne L D coverage bound ⟨z,hz,fz,nz⟩
  rw [all z hz fz,inner_smul_right] at moment
  have eq := mul_right_cancel₀ (mt inner_self_eq_zero.mp nz) moment
  have pos : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  have tr := (test _ z hz fz nz (all z hz fz)).2.1
  rw [eq,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pos).ne')] at tr
  have roots := harmonic_reciprocal_trace α β tr.symm
  have hu : ‖(β:ℂ)‖ = 1 := by
    rcases roots with h|h
    · rwa [h]
    rw [h,Units.val_inv_eq_inv_val,norm_inv,ha,inv_one]
  refine ⟨hu,⟨α,σ,ha,roots,hs,by rw [tr,hb]⟩,?_⟩
  intro t ht ft
  rw [all t ht ft,eq,ww_unitary_trace β hu]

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

/-- No packet action law is needed at w outside the good-place
window. The shell supplies both the target-level witness and the
unit-fixed vector, and only its summand needs a moment comparison. -/
theorem harmonic_shell_comparison [FiniteDimensional ℂ (KLFixed ν (harmonicArchSpace ν n) N)]
    (i : ι) (hi : i ∈ l) (hw : w ∉ E)
    (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (mem : (vec i).val ∈ Q)
    (L : L₀) (D : MixedFamily w L) (coverage : harmonicCircleCoverage w L D)
    (bound : harmonicLevelBound w ν n N Q)
    (β : ℂˣ) (moment : ∃ z ∈ Q, z ∈ M ∧ z ≠ 0 ∧
      ⟪z,harmonicDegreeOne w ν z⟫_ℂ =
        (Real.sqrt q:ℂ) * ((β:ℂ)+(β:ℂ)⁻¹) * ⟪z,z⟫_ℂ) :
    ‖(β:ℂ)‖ = 1 ∧
    (∫ y in sphericalSet w 1,
      U (ttFiniteInsert w (pglAtHomeo w y),1) (vec i).val ∂sphericalHaar w) =
        ((Real.sqrt q:ℂ) * ((2*(β:ℂ).re:ℝ):ℂ)) • (vec i).val := by
  have hv : (vec i).val ∈ KLFixed ν (harmonicArchSpace ν n) N :=
    (harmonic_level_sum_eq ν n _ (wwLevelIdeal_ne E A.R)).le (vec i).property
  have hn : (vec i).val ≠ 0 := by
    intro h
    have hu := packetShell_unit P A he bad low i hi
    rw [h,inner_zero_left] at hu
    exact zero_ne_one hu
  have fix : (vec i).val ∈ M := by
    intro k hk
    apply hv.2
    intro a
    by_cases e : a = w
    · subst a
      rwa [tt_finsert_same,wwLevelIdeal_exponent,dif_neg hw,kOneImage_zero]
    rw [tt_finsert_other _ _ e]
    exact harmonic_kl_one N a
  obtain ⟨z,hz,fz,nz,hm⟩ := moment
  obtain ⟨hu,_,all⟩ := harmonic_moment_pair w ν n N Q hq irr _ hv mem hn
    L D coverage bound β z hz fz nz hm
  exact ⟨hu,all _ mem fix⟩

end QuadraticTwists.Hilbert.Hecke
