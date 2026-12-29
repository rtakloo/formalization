import HilbertHarmonicTargetSpectrumMatch
import HilbertHarmonicCircleModel

/-! §§22–24, lines 5166–5169 and 5516–5518. A spanning family of
simultaneous Satake vectors suffices. Pairing with one member of
the family detects a nonzero eigenvector, with no requirement of
independence or simplicity and no restriction on the norm of the
good place. Local principal embeddings supply coverage separately. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Module
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
  (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "U" => traceRight (finitePGLHaar F) ν
variable {ι : Type} {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    (n : InfinitePlace F → ℕ)
variable (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν) (bad : ∀ j ∈ E, j.maximalIdeal.asIdeal ∈ S)
open Filter Topology
attribute [local instance] localMeas localBorel localProper hHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "N" => wwLevelIdeal E A.R
local notation "V" => KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E A.R)
local notation "W" => harmonicLevelSum ν n


omit [∀ j, (ν j).IsHaarMeasure] in
theorem harmonic_span_detect {I : Type} (u : I → H)
    (z : H) (hz : z ∈ Submodule.span ℂ (Set.range u)) (nz : z ≠ 0) :
    ∃ i, ⟪u i,z⟫_ℂ ≠ 0 := by
  by_contra! h
  have zero : ∀ y ∈ Submodule.span ℂ (Set.range u), ⟪y,z⟫_ℂ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact h i
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
    | smul c a _ ha => rw [inner_smul_left,ha,mul_zero]
  exact nz (inner_self_eq_zero.mp (zero z hz))

variable {I : Type} (u : I → Lp ℂ 2 (traceVolume (finitePGLHaar F) ν))
    (α : I → FinitePlace F → ℂˣ)
    (spanLevel : KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E A.R) =
      Submodule.span ℂ (Set.range u))
    (tempered : ∀ i, ∀ w ∉ E, ‖(α i w:ℂ)‖ = 1)
    (action : ∀ i, ∀ w ∉ E, harmonicDegreeOne w ν (u i) =
      ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ) *
        ((α i w:ℂ)+(α i w:ℂ)⁻¹)) • u i)

include spanLevel tempered action in
theorem harmonic_span_satake (z : H) (hz : z ∈ V) (nz : z ≠ 0) :
    ∃ i, ⟪u i,z⟫_ℂ ≠ 0 ∧ ∀ w ∉ E, ∀ c : ℂ, harmonicDegreeOne w ν z = c • z →
      c / (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ) =
        (α i w:ℂ)+(α i w:ℂ)⁻¹ ∧
      ‖c‖ / Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≤ 2 := by
  obtain ⟨i,hi⟩ := harmonic_span_detect ν u z (spanLevel ▸ hz) nz
  refine ⟨i,hi,?_⟩
  intro w hw c eig
  have sph (v : H) (hv : v ∈ V) : v ∈ harmonicUnitSpace w ν := by
    intro k hk
    apply hv.2
    intro a
    by_cases e : a = w
    · subst a
      rwa [tt_finsert_same,wwLevelIdeal_exponent,dif_neg hw,kOneImage_zero]
    rw [tt_finsert_other _ _ e]
    exact harmonic_kl_one (N) a
  have hu : u i ∈ V := by
    rw [spanLevel]
    exact Submodule.subset_span ⟨i,rfl⟩
  have eq := harmonic_degree_symmetric w ν (u i) z (sph _ hu) (sph _ hz)
  have ha := tempered i w hw
  rw [eig,action i w hw,inner_smul_right,inner_smul_left,ww_unitary_trace _ ha,
    map_mul,Complex.conj_ofReal,Complex.conj_ofReal] at eq
  have hc := mul_right_cancel₀ hi eq
  have hq : 0 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hp := Real.sqrt_pos.mpr hq
  rw [hc,ww_unitary_trace _ ha,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  refine ⟨rfl,?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel_left₀ _ hp.ne']
  exact mul_le_of_le_one_right (by norm_num) ((Complex.abs_re_le_norm _).trans_eq ha)

variable (principal : ∀ w ∉ E,
    ∃ (T : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
      (_ : MixedFamily w T),
    ∀ β : ℂˣ, ‖(β:ℂ)‖ = 1 → ∃ (j : T.D.Ω) (B : ttPrincipalSpace w β →ₗ[ℂ] T.D.X j),
      Function.Injective B ∧ ∀ (g : LocalPGL (fieldAt w)) f,
        B (ttPrincipalAction w β g f) = T.D.ρ j (originalEquiv w T g) (B f))

variable (occurs : ∀ Q : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)), harmonicReducing ν Q →
    (∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q) →
    (∃ v ∈ KLFixed ν (harmonicArchSpace ν n) (wwLevelIdeal E A.R), v ∈ Q ∧ v ≠ 0) →
    ∃ k : l, ∃ u, P.vector k u ∈ Q ∧ P.vector k u ≠ 0)

attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume (finitePGLHaar F) ν

include he bad spanLevel tempered action principal occurs in
theorem harmonic_span_raw_spectral
    (dim : ∀ B : Ideal (𝓞 F), B ≠ 0 → FiniteDimensional ℂ (KLFixed ν (harmonicArchSpace ν n) B))
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {s : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F s ξ)
    (vol : (ξ.restrict s).real Set.univ = 1)
    (ev : ∀ j, Even (n j+1)) (j : InfinitePlace F) (hj : 1 < n j+1)
    (model : ∀ k, harmonicDiskModel (ν k) (n k)) :
    ∃ (J : Type) (Q : J → Submodule ℂ H),
      (∀ i, IsClosed (Q i : Set H)) ∧
      (∀ i g, ∀ z ∈ Q i, U g z ∈ Q i) ∧
      (∀ i (Y : Submodule ℂ H), Y ≤ Q i → Y ≠ ⊥ → IsClosed (Y : Set H) →
        (∀ g, ∀ z ∈ Y, U g z ∈ Y) → Y = Q i) ∧
      (∀ i, ∃ z ∈ Q i, z ≠ 0 ∧ z ∈ continuousClasses (Ω) ∧
        ∃ u : Set (AdeleRing (𝓞 F) F), IsAddFundamentalDomain F u ξ ∧
          ∀ᵐ g ∂(m).prod (Measure.pi ν), ttConstantTerm ξ (⇑z) u g = 0) ∧
      (W) ≤ (⨆ i, Q i).topologicalClosure ∧ KLOperatorLaw ν (W) n ev ∧
      (∀ i u, P.fixedVector A i u ∈ W) ∧ KLFixed ν (W) N = P.fixedSpan A := by
  refine harmonic_target_raw_spectral ν n P A he bad ?_ ?_ occurs dim ξ hs vol ev j hj model
  · intro w hw
    obtain ⟨T,D,emb⟩ := principal w hw
    exact ⟨T,D,harmonic_circle_model w T D emb⟩
  · intro w hw z hz _ nz c eig
    obtain ⟨_,_,h⟩ := harmonic_span_satake ν n A u α spanLevel tempered action z hz nz
    exact (h w hw c eig).2

end QuadraticTwists.Hilbert.Hecke
