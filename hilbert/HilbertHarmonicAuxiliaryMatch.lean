import HilbertHarmonicTemperedEigen
import HilbertHarmonicLevelDichotomy

/-! §24, lines 5439–5440. Transfer a degree-one bound at an auxiliary
holomorphic level to arbitrary spherical eigenvectors of the same
irreducible summand, including vectors outside that level. -/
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

/-- The unordered pair remains well defined even if the two roots agree. -/
theorem harmonic_reciprocal_trace (a b : ℂˣ)
    (h : (a:ℂ)+(a:ℂ)⁻¹ = (b:ℂ)+(b:ℂ)⁻¹) : b = a ∨ b = a⁻¹ := by
  have e : ((b:ℂ)-(a:ℂ))*((b:ℂ)-(a:ℂ)⁻¹) = 0 := by
    calc
      _ = (b:ℂ)^2 - (b:ℂ)*((a:ℂ)+(a:ℂ)⁻¹) + (a:ℂ)*(a:ℂ)⁻¹ := by ring
      _ = 0 := by
        rw [h,mul_inv_cancel₀ a.ne_zero,mul_add,mul_inv_cancel₀ b.ne_zero]
        ring
  rcases mul_eq_zero.mp e with h|h
  · exact Or.inl (Units.ext (sub_eq_zero.mp h))
  right
  apply Units.ext
  rw [Units.val_inv_eq_inv_val]
  exact sub_eq_zero.mp h

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
  (w : FinitePlace F) (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
  (n : InfinitePlace F → ℕ) (B : Ideal (𝓞 F))
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "U" => traceRight (finitePGLHaar F) ν
local notation "V" => KLFixed ν (harmonicArchSpace ν n) B
local notation "M" => harmonicUnitSpace w ν
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "L₀" => TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w)

theorem harmonic_auxiliary_scalar [FiniteDimensional ℂ (V)]
    (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (v : H) (hv : v ∈ V) (hvq : v ∈ Q) (hne : v ≠ 0)
    (L : L₀) (D : MixedFamily w L) (coverage : harmonicCircleCoverage w L D)
    (bound : harmonicLevelBound w ν n B Q)
    (sph : ∃ z ∈ Q, z ∈ M ∧ z ≠ 0) :
    ∃ (α : ℂˣ) (σ : L.D.Ω), ‖(α:ℂ)‖ = 1 ∧ (D.label σ).1 = 0 ∧
      (D.family.table σ).table.b = ((α:ℂ)+(α:ℂ)⁻¹) * (Real.sqrt q:ℂ)⁻¹ ∧
      (∀ t ∈ Q, t ∈ M → harmonicDegreeOne w ν t = (((q:ℂ)+1)*(D.x σ:ℂ)) • t) ∧
      ∀ (c : ℂ) (t : H), t ∈ Q → t ∈ M → t ≠ 0 → harmonicDegreeOne w ν t = c • t →
        c = ((q:ℂ)+1)*(D.x σ:ℂ) ∧
        c / (Real.sqrt q:ℂ) = (α:ℂ)+(α:ℂ)⁻¹ ∧ ‖c‖ / Real.sqrt q ≤ 2 ∧
        ∀ β : ℂˣ, c / (Real.sqrt q:ℂ) = (β:ℂ)+(β:ℂ)⁻¹ → β = α ∨ β = α⁻¹ := by
  obtain ⟨z,hz,fz,nz⟩ := sph
  obtain ⟨_,α,σ,ha,hs,hb,all⟩ := harmonic_tempered_level w ν n B Q hq irr v hv hvq hne
    (Or.inr ⟨z,hz,nz,fz⟩) L D coverage bound
  have eq := tt_mixed_match w L D σ hs α ha hb
  refine ⟨α,σ,ha,hs,hb,fun t ht ft => by rw [eq,all t ht ft],?_⟩
  intro c t ht ft nt eig
  have he : c = (Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ) :=
    smul_left_injective ℂ nt (eig.symm.trans (all t ht ft))
  have hq' : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  have hp := Real.sqrt_pos.mpr hq'
  have trace : c / (Real.sqrt q:ℂ) = (α:ℂ)+(α:ℂ)⁻¹ := by
    rw [he,ww_unitary_trace α ha,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
  refine ⟨he.trans eq.symm,trace,?_,fun β h => harmonic_reciprocal_trace α β (trace.symm.trans h)⟩
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_div_cancel_left₀ _ hp.ne']
  exact mul_le_of_le_one_right (by norm_num) ((Complex.abs_re_le_norm _).trans_eq ha)

/-- No membership at the auxiliary level is requested of the test
eigenvector. Its nonvanishing supplies the spherical witness there. -/
theorem harmonic_auxiliary_match [FiniteDimensional ℂ (V)]
    (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (v : H) (hv : v ∈ V) (hvq : v ∈ Q) (hne : v ≠ 0)
    (L : L₀) (D : MixedFamily w L) (coverage : harmonicCircleCoverage w L D)
    (bound : harmonicLevelBound w ν n B Q)
    (c : ℂ) (z : H) (hz : z ∈ Q) (fz : z ∈ M) (nz : z ≠ 0)
    (eig : harmonicDegreeOne w ν z = c • z) :
    ∃ (L' : L₀) (D' : MixedFamily w L') (σ : L'.D.Ω), (D'.label σ).1 = 0 ∧
      c = ((q:ℂ)+1)*(D'.x σ:ℂ) := by
  obtain ⟨_,σ,_,hs,_,_,h⟩ := harmonic_auxiliary_scalar w ν n B Q hq irr v hv hvq hne
    L D coverage bound ⟨z,hz,fz,nz⟩
  exact ⟨L,D,σ,hs,(h c z hz fz nz eig).1⟩

variable {ι : Type} {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
variable (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν) (bad : ∀ j ∈ E, j.maximalIdeal.asIdeal ∈ S)
local notation "N" => wwLevelIdeal E A.R

/- The choices are made once for all spherical vectors in each
retained summand, with no norm cutoff on the good places. -/
include he bad in
theorem harmonic_auxiliary_density {I : Type} (W : Submodule ℂ H) (Q : I → Submodule ℂ H)
    (hq : ∀ i, harmonicReducing ν (Q i))
    (irr : ∀ i Y, Y ≤ Q i → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q i)
    (hw : W ≤ (⨆ i, Q i).topologicalClosure)
    (rotW : ∀ z ∈ W, harmonicRotation ν n z)
    (model : ∀ j, harmonicDiskModel (ν j) (n j))
    (T : ∀ j : FinitePlace F, TracePlace j (mixedTraceChar j) (localExponent (differentIdeal ℤ (𝓞 F)) j))
    (D : ∀ j, MixedFamily j (T j))
    (cover : ∀ j ∉ E, harmonicCircleCoverage j (T j) (D j))
    (aux : ∀ i, ∃ B : Ideal (𝓞 F),
      FiniteDimensional ℂ (KLFixed ν (harmonicArchSpace ν n) B) ∧
      (∃ v ∈ KLFixed ν (harmonicArchSpace ν n) B, v ∈ Q i ∧ v ≠ 0) ∧
      ((∃ y ∈ KLFixed ν (Q i) N, y ≠ 0) →
        ∀ j ∉ E, harmonicLevelBound j ν n B (Q i)))
    (retained : ∀ i, (∃ y ∈ KLFixed ν (Q i) N, y ≠ 0) →
      ∃ k : l, ∃ u, P.vector k u ∈ Q i ∧ P.vector k u ≠ 0) :
    W ≤ (Submodule.span ℂ (harmonicFreeTensors P A ∪ harmonicObstructed A ν)).topologicalClosure ∧
    ((∀ i u, P.fixedVector A i u ∈ W) → KLFixed ν W N = P.fixedSpan A) ∧
    ∀ i, (∃ y ∈ KLFixed ν (Q i) N, y ≠ 0) →
      ∃ (α : {j : FinitePlace F // j ∉ E} → ℂˣ)
        (σ : ∀ j : {j : FinitePlace F // j ∉ E}, (T j.val).D.Ω),
      ∀ j : {j : FinitePlace F // j ∉ E}, let w := j.val
           let r := Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
           ‖(α j:ℂ)‖ = 1 ∧ ((D w).label (σ j)).1 = 0 ∧
           ((D w).family.table (σ j)).table.b = ((α j:ℂ)+(α j:ℂ)⁻¹) * (r:ℂ)⁻¹ ∧
           ∀ t ∈ Q i, t ∈ harmonicUnitSpace w ν → harmonicDegreeOne w ν t =
             ((r:ℂ) * ((2*(α j:ℂ).re:ℝ):ℂ)) • t := by
  have h := harmonic_level_density ν n P A he bad W Q hq irr hw rotW model
    (fun i => by obtain ⟨B',fd,u,_⟩ := aux i; exact ⟨B',fd,u⟩) (by
      intro i target
      refine ⟨retained i target,?_⟩
      obtain ⟨B',fd,⟨v,hv,hvq,nv⟩,bound⟩ := aux i
      letI : FiniteDimensional ℂ (KLFixed ν (harmonicArchSpace ν n) B') := fd
      intro j hj
      exact harmonic_auxiliary_match j ν n B' (Q i) (hq i) (irr i) v hv hvq nv
        (T j) (D j) (cover j hj) (bound target j hj))
  refine ⟨h.1,h.2,?_⟩
  intro i target
  obtain ⟨B',fd,⟨v,hv,hvq,nv⟩,bound⟩ := aux i
  letI : FiniteDimensional ℂ (KLFixed ν (harmonicArchSpace ν n) B') := fd
  have fix (j : {j : FinitePlace F // j ∉ E}) :
      ∃ u ∈ Q i, u ≠ 0 ∧ u ∈ harmonicUnitSpace j.val ν := by
    obtain ⟨y,hy,ny⟩ := target
    refine ⟨y,hy.1,ny,?_⟩
    intro k hk
    apply hy.2
    intro a
    by_cases e : a = j.val
    · subst a
      rwa [tt_finsert_same,wwLevelIdeal_exponent,dif_neg j.property,kOneImage_zero]
    rw [tt_finsert_other _ _ e]
    exact harmonic_kl_one N a
  choose α σ hσ using fun j : {j : FinitePlace F // j ∉ E} =>
    (harmonic_tempered_level j.val ν n B' (Q i) (hq i) (irr i) v hv hvq nv
      (Or.inr (fix j)) (T j.val) (D j.val) (cover j.val j.property)
      (bound target j.val j.property)).2
  exact ⟨α,σ,hσ⟩

end QuadraticTwists.Hilbert.Hecke
