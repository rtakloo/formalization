import HilbertHarmonicShellRecurrence
import HilbertTTPrincipalClosure
import HilbertMixedTraceExact
import HilbertHarmonicCoefficientInsertion

/-!
# §24, lines 5439–5440. Omitted places via the mixed local model

Use the degree-zero and degree-one moments from WW-F545 on the same
local model. Their common Haar scale cancels. The adjoints of the
total family in WW-F542 detect the residual in a global summand, so
the selected global vector need not lie in an individual local slice.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset ContinuousLinearMap
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar projMeas projBorel
  localPGLMeas localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff
  localPGLHaar_isHaar sphericalHaar_finite
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)


section Local
variable (σ : L.D.Ω)
local notation "V" => invariantSpace L.D (D.family.levels 0) σ
local notation "ρ" => L.D.ρ σ

theorem tt_mixed_raw_scale (v : L.D.X σ) (r : ℕ) :
    (∫ g, harmonicRaw w L r g • ρ g v ∂L.D.μ) =
      L.D.μ.real (D.family.levels 0) •
        (∫ y in sphericalSet w r, ρ (L.H.e y) v ∂sphericalHaar w) := by
  have eq (x : LocalPGL (fieldAt w)) :
      harmonicRaw w L r (originalEquiv w L x) • ρ (originalEquiv w L x) v =
        (sphericalSet w r).indicator (fun y => ρ (L.H.e y) v) ((pglAtHomeo w).symm x) := by
    rw [harmonicRaw,harmonicShell,Function.comp_apply,ContinuousMulEquiv.symm_apply_apply]
    simp only [pglShell,Function.comp_apply,sphericalTest]
    by_cases hx : (pglAtHomeo w).symm x ∈ sphericalSet w r
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (shell_positive w r).ne'),one_smul]
      rfl
    rw [Set.indicator_of_not_mem hx,Set.indicator_of_not_mem hx,mul_zero,zero_smul]
  have he : MeasurableEmbedding (originalEquiv w L) := (originalEquiv w L).toHomeomorph.measurableEmbedding
  conv_lhs => rw [original_scale w L D.family,integral_smul_measure,
    he.integral_map]
  simp_rw [eq]
  rw [← integral_indicator (spherical_set_open w r).measurableSet,
    sphericalHaar,(pglAtHomeo w).symm.measurableEmbedding.integral_map]
  rfl

theorem tt_mixed_local (hc : BallConductor (F:=F) w τ d) (v : L.D.X σ) (hv : v ∈ V) :
    (∫ y in sphericalSet w 1, ρ (L.H.e y) v ∂sphericalHaar w) =
      (((q:ℂ)+1)*(D.x σ:ℂ)) • v := by
  by_cases hz : v = 0
  · simp [hz]
  let u := (‖v‖:ℂ)⁻¹ • v
  have hu : u ∈ V := (V).smul_mem _ hv
  have hn : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg v),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have h0 : (∫ y in sphericalSet w 0, ρ (L.H.e y) u ∂sphericalHaar w) = u := by
    have fixed (y) (hy : y ∈ sphericalSet w 0) : ρ (L.H.e y) u = u := by
      rw [spherical_zero] at hy
      obtain ⟨m,hm,rfl⟩ := hy
      exact hu _ ((D.family.member 0 _).mpr ⟨m,hm,rfl⟩)
    rw [setIntegral_congr_fun (spherical_set_open w 0).measurableSet (g:=fun _ => u) fixed,
      setIntegral_const,Measure.real,spherical_zero,sphericalHaar_mass,ENNReal.toReal_one,one_smul]
  have h := harmonic_raw_eigen w L D σ u hc hu hn 1
  rw [harmonic_moment_recursion w L D σ u hc hu hn 0,if_pos rfl,mul_zero,sub_zero,mul_smul,
    ← harmonic_raw_eigen w L D σ u hc hu hn 0,tt_mixed_raw_scale w L D,
    tt_mixed_raw_scale w L D,h0,smul_comm] at h
  have e := smul_right_injective (L.D.X σ) (D.family.positive 0).ne' h
  have ev : v = (‖v‖:ℂ) • u := (smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr hz)) v).symm
  conv_lhs => rw [ev]
  simp_rw [map_smul,integral_smul,e]
  rw [smul_comm,← ev]

end Local

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
variable [Countable F] [IsTotallyReal F]
local notation "m₀" => finitePGLHaar F
variable (η : InfinitePlace F → Measure RealPGL) [∀ v, (η v).IsHaarMeasure]
local notation "H₀" => Lp ℂ 2 (traceVolume m₀ η)
local notation "R" => traceRight (finitePGLHaar F) η
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup F))

theorem tt_mixed_adjoint (σ : L.D.Ω) (b : L.D.X σ →L[ℂ] H₀)
    (hb : ∀ m z, b (L.D.ρ σ (L.H.e (projAt w m)) z) = R (harmonicInsert w m) (b z))
    (y : ProjectiveAt w) (v : H₀) :
    adjoint b (R (J (pglAtHomeo w y)) v) = L.D.ρ σ (L.H.e y) (adjoint b v) := by
  obtain ⟨m,rfl⟩ := Quotient.mk_surjective y
  change adjoint b (R (harmonicInsert w m) v) = L.D.ρ σ (L.H.e (projAt w m)) (adjoint b v)
  apply ext_inner_left ℂ
  intro x
  obtain ⟨z,rfl⟩ := (L.D.ρ σ (L.H.e (projAt w m))).surjective x
  rw [adjoint_inner_right,hb,LinearIsometryEquiv.inner_map_map,← adjoint_inner_right]
  exact (ambient_unitary w L.D L.ψ L.P L.h L.H σ (L.H.e (projAt w m)) z (adjoint b v)).symm

/-- A single local intertwiner with a nonzero image in the summand
determines every spherical vector there, including multiplicities. -/
theorem tt_mixed_summand (hc : BallConductor (F:=F) w τ d)
    (σ : L.D.Ω) (Q : Submodule ℂ H₀) (hq : IsClosed (Q : Set H₀))
    (iq : ∀ x, ∀ z ∈ Q, R x z ∈ Q)
    (irr : ∀ W : Submodule ℂ H₀, W ≤ Q → W ≠ ⊥ → IsClosed (W : Set H₀) →
      (∀ x, ∀ z ∈ W, R x z ∈ W) → W = Q)
    (A : L.D.X σ →L[ℂ] H₀)
    (ha : ∀ m z, A (L.D.ρ σ (L.H.e (projAt w m)) z) = R (harmonicInsert w m) (A z))
    (u : L.D.X σ) (hu : A u ∈ Q) (hn : A u ≠ 0)
    (v : H₀) (hv : v ∈ Q) (fix : ∀ k ∈ unitAt w, R (J k) v = v) :
    (∫ y in sphericalSet w 1, R (J (pglAtHomeo w y)) v ∂sphericalHaar w) =
      (((q:ℂ)+1)*(D.x σ:ℂ)) • v := by
  obtain ⟨B,hB,ht⟩ := harmonic_slice_total w m₀ η L σ A ha Q hq iq irr u hu hn
  let f := fun y => R (J (pglAtHomeo w y)) v
  let μ := (sphericalHaar w).restrict (sphericalSet w 1)
  letI : T2Space (ProjectiveAt w) := (pglAtHomeo w).isEmbedding.t2Space
  have hi : Integrable f μ :=
    ((traceRight_continuous m₀ η v).comp
      (((tt_good_insert_continuous w).comp (pglAtHomeo w).continuous).prodMk
        continuous_const)).continuousOn.integrableOn_compact (spherical_set_compact w 1)
  have mem : (∫ y, f y ∂μ) ∈ Q := by
    letI : CompleteSpace Q := hq.completeSpace_coe
    let k : ProjectiveAt w → Q := fun y => ⟨f y,iq _ _ hv⟩
    have e : (∫ y, f y ∂μ) = Q.subtypeₗᵢ (∫ y, k y ∂μ) := Q.subtypeₗᵢ.integral_comp_comm k
    rw [e]
    exact (∫ y, k y ∂μ).property
  rw [← sub_eq_zero]
  apply Classical.byContradiction
  intro nz
  obtain ⟨b,hb,hne⟩ := harmonic_find_slice B _ nz (ht (Q.sub_mem mem (Q.smul_mem (((q:ℂ)+1)*(D.x σ:ℂ)) hv)))
  have fixed : adjoint b v ∈ invariantSpace L.D (D.family.levels 0) σ := by
    intro g hg
    obtain ⟨m,hm,rfl⟩ := (D.family.member 0 g).mp hg
    have hk : pglAtHomeo w (projAt w m) ∈ unitAt w := by
      rw [← level_zero_unit,Set.mem_preimage,Homeomorph.symm_apply_apply]
      exact ⟨m,hm,rfl⟩
    exact (tt_mixed_adjoint w L η σ b (hB _ hb) (projAt w m) v).symm.trans
      (congrArg (adjoint b) (fix _ hk))
  apply hne
  rw [map_sub,map_smul,← (adjoint b).integral_comp_comm hi]
  simp only [f,tt_mixed_adjoint w L η σ b (hB _ hb)]
  exact sub_eq_zero.mpr (tt_mixed_local w L D σ hc _ fixed)

/-- A single coefficient identity on arbitrary local and global vectors
suffices for the local occurrence used in the tail theorem. -/
theorem tt_mixed_slice_coeff (σ : L.D.Ω)
    (u : L.D.X σ) (v : H₀)
    (coeff : ∀ m, ⟪u,L.D.ρ σ (L.H.e (projAt w m)) u⟫_ℂ =
      ⟪v,R (harmonicInsert w m) v⟫_ℂ) :
    ∃ A : L.D.X σ →L[ℂ] H₀,
      (∀ m z, A (L.D.ρ σ (L.H.e (projAt w m)) z) = R (harmonicInsert w m) (A z)) ∧
      A u = v := by
  let S : LocalPGL (fieldAt w) → L.D.X σ ≃ₗᵢ[ℂ] L.D.X σ := fun g =>
    { toLinearEquiv := (L.D.ρ σ (originalEquiv w L g)).toLinearEquiv
      norm_map' := L.D.norm σ (originalEquiv w L g) }
  have rep (g h : LocalPGL (fieldAt w)) (z : L.D.X σ) : S (g*h) z = S g (S h z) := by
    change L.D.ρ σ (originalEquiv w L (g*h)) z = _
    rw [map_mul,L.D.rep]
    rfl
  have mul (g h : LocalPGL (fieldAt w)) : J (g*h) = J g * J h := by
    refine Prod.ext (Subtype.ext (funext fun a => ?_)) (one_mul _).symm
    change ttFiniteInsert w (g*h) a = ttFiniteInsert w g a * ttFiniteInsert w h a
    by_cases e : a = w
    · subst a; simp only [tt_finsert_same]
    simp only [tt_finsert_other _ _ e,one_mul]
  have act (g h : LocalPGL (fieldAt w)) (z : H₀) : R (J (g*h)) z = R (J g) (R (J h) z) :=
    (congrArg (fun x => R x z) (mul g h)).trans (traceRight_mul _ _ _ _ _)
  have ev (m : InvertibleAt w) (z : L.D.X σ) :
      S (pglAtHomeo w (projAt w m)) z = L.D.ρ σ (L.H.e (projAt w m)) z := by
    change L.D.ρ σ (L.H.e ((pglAtHomeo w).symm (pglAtHomeo w (projAt w m)))) z = _
    rw [Homeomorph.symm_apply_apply]
  have hc (g : LocalPGL (fieldAt w)) : ⟪u,S g u⟫_ℂ = ⟪v,R (J g) v⟫_ℂ := by
    obtain ⟨m,rfl⟩ := pglAt_surj w g
    rw [ev]
    exact coeff m
  obtain ⟨A,e,h⟩ := harmonic_graph_intertwiner S (fun g => R (J g)) rep act u v hc
  refine ⟨A,?_,e⟩
  intro m z
  rw [← ev]
  exact h _ _

section Packet

omit [Countable F] [IsTotallyReal F] in
theorem tt_mixed_match (σ : L.D.Ω) (hs : (D.label σ).1 = 0)
    (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1)
    (hb : (D.family.table σ).table.b = ((α:ℂ)+(α:ℂ)⁻¹) * (Real.sqrt q:ℂ)⁻¹) :
    ((q:ℂ)+1)*(D.x σ:ℂ) = (Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ) := by
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  have hr := Real.sqrt_pos.mpr hq
  obtain ⟨a,b,_,_,h,hx⟩ := (harmonic_satake_coordinate w L D σ hs).2
  have e := mul_right_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')) (hb.symm.trans h)
  rw [← ww_unitary_trace α ha,e,← hx,← Complex.ofReal_one,← Complex.ofReal_add,
    ← Complex.ofReal_mul,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [← mul_assoc,mul_add,← pow_two,Real.sq_sqrt hq.le,mul_inv_cancel₀ hr.ne']

local notation "P" => FinitePlace F
variable (E : Finset (FinitePlace F))
    (T : ∀ j ∈ E, TracePlace j (mixedTraceChar j) (localExponent (differentIdeal ℤ (𝓞 F)) j))
    (A : WWLevelData E mixedTraceChar T)

/-- Alternative input to the omitted-place clause in the packet.
Use the same family of local objects as at the places inside the cutoff. -/
theorem tt_mixed_tail {ι : Type} {cusp : Submodule ℂ H₀} (p : Finset ι) (B : ℝ)
    (vec : ι → KLFixed η cusp (wwLevelIdeal E A.R))
    (sat : ι → FinitePlace F → ℂˣ)
    (ha : ∀ i ∈ p, ∀ j : P, j ∉ E → ‖(sat i j:ℂ)‖ = 1)
    (N : ∀ j : P, TracePlace j (mixedTraceChar j) (localExponent (differentIdeal ℤ (𝓞 F)) j))
    (D₀ : ∀ j, MixedFamily j (N j)) (x : ∀ j, ι → (N j).D.Ω)
    (hs : ∀ i ∈ p, ∀ j : P, j ∉ E → ((D₀ j).label (x j i)).1 = 0)
    (hb : ∀ i ∈ p, ∀ j : P, j ∉ E → B < (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ) →
      ((D₀ j).family.table (x j i)).table.b =
        ((sat i j:ℂ)+(sat i j:ℂ)⁻¹) * (Real.sqrt (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹)
    (Q : ι → Submodule ℂ H₀) (hq : ∀ i ∈ p, IsClosed (Q i : Set H₀))
    (iq : ∀ i ∈ p, ∀ g, ∀ z ∈ Q i, R g z ∈ Q i)
    (irr : ∀ i ∈ p, ∀ W : Submodule ℂ H₀, W ≤ Q i → W ≠ ⊥ → IsClosed (W : Set H₀) →
      (∀ g, ∀ z ∈ W, R g z ∈ W) → W = Q i)
    (mem : ∀ i ∈ p, (vec i).val ∈ Q i)
    (hit : ∀ i ∈ p, ∀ j : P, j ∉ E → B < (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ) →
      ∃ b : (N j).D.X (x j i) →L[ℂ] H₀,
        (∀ m z, b ((N j).D.ρ (x j i) ((N j).H.e (projAt j m)) z) =
          R (harmonicInsert j m) (b z)) ∧ ∃ u, b u ∈ Q i ∧ b u ≠ 0) :
    ∀ i ∈ p, ∀ j : P, j ∉ E → B < (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ) →
      (∫ y in sphericalSet j 1,
        R (ttFiniteInsert j (pglAtHomeo j y),1) (vec i).val ∂sphericalHaar j) =
      ((Real.sqrt (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ):ℂ) *
        ((2*(sat i j:ℂ).re:ℝ):ℂ)) • (vec i).val := by
  intro i hi j hj hB
  obtain ⟨b,inter,u,hu,hn⟩ := hit i hi j hj hB
  rw [← tt_mixed_match j (N j) (D₀ j) (x j i) (hs i hi j hj) (sat i j)
    (ha i hi j hj) (hb i hi j hj hB)]
  refine tt_mixed_summand j (N j) (D₀ j) η (mixed_trace_exact j) (x j i)
    (Q i) (hq i hi) (iq i hi) (irr i hi) b inter u hu hn _ (mem i hi) ?_
  intro k hk
  apply tt_omitted_fixed η E T A (vec i)
  constructor
  · intro a _
    by_cases h : a = j
    · subst a; rwa [tt_finsert_same]
    rw [tt_finsert_other _ _ h]
    exact (integralPGL _).one_mem
  change finiteProjection E (ttFiniteInsert j k) = 1
  funext a
  exact tt_finsert_other j a.val (fun e => hj (e ▸ a.property)) k

end Packet

end QuadraticTwists.Hilbert.Hecke
