import HilbertHarmonicLevelEigen

/-! §24, lines 5439–5440. Reality before the local parameter is chosen.
Cartan inversion makes each local translate symmetric between unit-fixed
vectors. Use the normalized Ramanujan bound of §22, lines 5166–5169,
as an explicit input, separately from coverage of the tempered circle. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical InnerProductSpace ComplexConjugate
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
    (n : InfinitePlace F → ℕ) (N : Ideal (𝓞 F))
local notation "m" => finitePGLHaar F
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
local notation "V" => KLFixed ν (harmonicArchSpace ν n) N
local notation "M" => harmonicUnitSpace w ν
local notation "G" => LocalPGL (fieldAt w)
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup F))
local notation "U" => unitAt w
local notation "μ" => localPGLHaar w
local notation "C" => (Homeomorph.symm (pglAtHomeo w) ⁻¹' sphericalSet w 1)

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_cartan_inverse (f : G → ℂ)
    (left : ∀ g k, k ∈ U → f (k*g) = f g) (right : ∀ g k, k ∈ U → f (g*k) = f g)
    (g : G) : f g⁻¹ = f g := by
  obtain ⟨l,hl,r,hr,z,h⟩ := harmonic_cartan w g
  have e : (localClass (mellinUnit z))⁻¹ = localClass (mellinUnit z⁻¹) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [tt_spherical_mul w,inv_mul_cancel]
    simp only [mixed_mellin_one,map_one]
  have a := harmonic_cartan_even w f left right z
  dsimp only at h a
  rw [← e,← h,mul_inv_rev,mul_inv_rev,left _ _ ((integralPGL _).inv_mem hr),
    right _ _ ((integralPGL _).inv_mem hl),right _ _ hr,left _ _ hl] at a
  exact a

theorem harmonic_unit_symmetric (x y : H) (hx : x ∈ M) (hy : y ∈ M)
    (g : G) : ⟪x,R (J g) y⟫_ℂ = ⟪R (J g) x,y⟫_ℂ := by
  let f := fun a => ⟪x,R (J a) y⟫_ℂ
  have left (a k : G) (hk : k ∈ U) : f (k*a) = f a := by
    have h := (R (J k)).inner_map_map x (R (J a) y)
    rw [hx k hk,← traceRight_mul,← harmonic_level_insert_mul] at h
    exact h
  have right (a k : G) (hk : k ∈ U) : f (a*k) = f a := by
    unfold f
    rw [harmonic_level_insert_mul,traceRight_mul,hy k hk]
  refine (harmonic_cartan_inverse w f left right g).symm.trans ?_
  change ⟪x,R (J g⁻¹) y⟫_ℂ = _
  rw [← (R (J g)).inner_map_map x,← traceRight_mul,← harmonic_level_insert_mul,
    mul_inv_cancel,hy 1 (integralPGL _).one_mem]

def harmonicDegreeOne (x : H) : H :=
  ∫ y in sphericalSet w 1, R (J (pglAtHomeo w y)) x ∂sphericalHaar w

theorem harmonic_degree_symmetric (x y : H) (hx : x ∈ M) (hy : y ∈ M) :
    ⟪x,harmonicDegreeOne w ν y⟫_ℂ = ⟪harmonicDegreeOne w ν x,y⟫_ℂ := by
  letI : IsFiniteMeasureOnCompacts (sphericalHaar w) := sphericalHaar_finite w
  letI : T2Space (ProjectiveAt w) := (pglAtHomeo w).isEmbedding.t2Space
  have hi (z : H) : IntegrableOn (fun g => R (J (pglAtHomeo w g)) z)
      (sphericalSet w 1) (sphericalHaar w) :=
    ((traceRight_continuous m ν z).comp
      (((tt_good_insert_continuous w).comp (pglAtHomeo w).continuous).prodMk
        continuous_const)).continuousOn.integrableOn_compact (spherical_set_compact w 1)
  unfold harmonicDegreeOne
  rw [← integral_inner (hi y) x,← inner_conj_symm _ y,← integral_inner (hi x) y,
    ← integral_conj]
  apply integral_congr_ae
  filter_upwards with g
  rw [inner_conj_symm]
  exact harmonic_unit_symmetric w ν x y hx hy _

theorem harmonic_degree_real (x : H) (hx : x ∈ M) (hn : x ≠ 0)
    (c : ℂ) (eigen : harmonicDegreeOne w ν x = c • x) : (c.re:ℂ) = c := by
  have h := harmonic_degree_symmetric w ν x x hx hx
  rw [eigen,inner_smul_right,inner_smul_left] at h
  exact Complex.conj_eq_iff_re.mp (mul_right_cancel₀ (mt inner_self_eq_zero.mp hn) h.symm)

/-- The two endpoints are allowed. The Satake polynomial can have a
repeated root and no division by the difference of roots occurs. -/
theorem harmonic_tempered_parameter (t : ℝ) (ht : |t| ≤ 2) :
    ∃ α : ℂˣ, ‖(α:ℂ)‖ = 1 ∧ (α:ℂ)+(α:ℂ)⁻¹ = (t:ℂ) := by
  let θ := Real.arccos (t/2)
  let α := Units.mk0 (Complex.exp (θ*Complex.I)) (Complex.exp_ne_zero _)
  have ha : ‖(α:ℂ)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have he : (α:ℂ).re = t/2 := by
    change (Complex.exp (θ*Complex.I)).re = _
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    rw [Complex.exp_re,Complex.mul_re,Complex.mul_im]
    simp [θ,Real.cos_arccos (show -1 ≤ t/2 by linarith) (show t/2 ≤ 1 by linarith)]
  refine ⟨α,ha,?_⟩
  rw [ww_unitary_trace α ha,he,show 2*(t/2) = t by ring]


local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "L₀" => TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w)

/-- Coverage is a statement about the local table alone. It quantifies
over the entire unit circle, independently of the global spectrum. -/
def harmonicCircleCoverage (L : L₀) (D : MixedFamily w L) : Prop :=
  ∀ α : ℂˣ, ‖(α:ℂ)‖ = 1 → ∃ σ : L.D.Ω, (D.label σ).1 = 0 ∧
    (D.family.table σ).table.b = ((α:ℂ)+(α:ℂ)⁻¹) * (Real.sqrt q:ℂ)⁻¹

/-- The Ramanujan input is only a bound on a scalar in the actual
finite-level intersection. Neither reality nor a local model is assumed. -/
def harmonicLevelBound (Q : Submodule ℂ H) : Prop :=
  ∀ z ∈ V, z ∈ Q → z ∈ M → z ≠ 0 → ∀ c : ℂ, harmonicDegreeOne w ν z = c • z →
    ‖c‖ / Real.sqrt q ≤ 2

theorem harmonic_degree_match (L : L₀) (D : MixedFamily w L)
    (coverage : harmonicCircleCoverage w L D)
    (z : H) (hz : z ∈ M) (hn : z ≠ 0) (c : ℂ)
    (eigen : harmonicDegreeOne w ν z = c • z) (bound : ‖c‖ / Real.sqrt q ≤ 2) :
    ∃ (α : ℂˣ) (σ : L.D.Ω), ‖(α:ℂ)‖ = 1 ∧
      (α:ℂ)+(α:ℂ)⁻¹ = c / (Real.sqrt q:ℂ) ∧ (D.label σ).1 = 0 ∧
      (D.family.table σ).table.b = ((α:ℂ)+(α:ℂ)⁻¹) * (Real.sqrt q:ℂ)⁻¹ ∧
      c = ((q:ℂ)+1)*(D.x σ:ℂ) := by
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  have hr := Real.sqrt_pos.mpr hq
  have h : |c.re / Real.sqrt q| ≤ 2 := by
    rw [abs_div,abs_of_pos hr]
    exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm c) hr.le).trans bound
  obtain ⟨α,ha,ht⟩ := harmonic_tempered_parameter _ h
  rw [Complex.ofReal_div,harmonic_degree_real w ν z hz hn c eigen] at ht
  obtain ⟨σ,hs,hb⟩ := coverage α ha
  refine ⟨α,σ,ha,ht,hs,hb,?_⟩
  rw [tt_mixed_match w L D σ hs α ha hb,← ww_unitary_trace α ha,ht,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne')]

theorem harmonic_tempered_level [FiniteDimensional ℂ (V)]
    (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (v : H) (hv : v ∈ V) (hvq : v ∈ Q) (hne : v ≠ 0)
    (sph : localExponent N w = 0 ∨ ∃ u ∈ Q, u ≠ 0 ∧ u ∈ M)
    (L : L₀) (D : MixedFamily w L)
    (coverage : harmonicCircleCoverage w L D)
    (bound : harmonicLevelBound w ν n N Q) :
    harmonicMixedOccurrence w ν Q ∧
      ∃ (α : ℂˣ) (σ : L.D.Ω), ‖(α:ℂ)‖ = 1 ∧ (D.label σ).1 = 0 ∧
        (D.family.table σ).table.b = ((α:ℂ)+(α:ℂ)⁻¹) * (Real.sqrt q:ℂ)⁻¹ ∧
        ∀ t ∈ Q, t ∈ M → harmonicDegreeOne w ν t =
          ((Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ)) • t := by
  obtain ⟨c,⟨z,hz,hqz,fz,ne,he⟩,matchc⟩ :=
    harmonic_level_occurrence w ν n N Q hq irr v hv hvq hne sph
  obtain ⟨α,σ,ha,_,hs,hb,eq⟩ :=
    harmonic_degree_match w ν L D coverage z fz ne c he (bound z hz hqz fz ne c he)
  obtain ⟨hit,β,hβ,hb',all⟩ := matchc L D σ hs eq
  refine ⟨hit,α,σ,ha,hs,hb,?_⟩
  intro t ht ft
  rw [← tt_mixed_match w L D σ hs α ha hb,tt_mixed_match w L D σ hs β hβ hb']
  exact all t ht ft

end QuadraticTwists.Hilbert.Hecke
