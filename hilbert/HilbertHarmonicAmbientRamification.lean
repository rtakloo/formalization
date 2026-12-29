import HilbertHarmonicAmbientDisk

/-! §24, v1 lines 5488–5494. Outside finitely many places, the component
of an admitted restricted tensor is spherical. The argument compares
the level-zero averages with one continuous global matrix coefficient. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical InnerProductSpace
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

/-- At a level with no fixed vectors, the diagonal coefficient cannot
stay within half a unit of one on the whole compact subgroup. -/
theorem harmonic_level_coefficient_gap (D : TestDual) (K : Subgroup D.G)
    (hc : IsCompact (K : Set D.G)) (mass : D.μ K = 1)
    (σ : D.Ω) [FiniteDimensional ℂ (invariantSpace D K σ)]
    (dim : Module.finrank ℂ (invariantSpace D K σ) = 0) (u : D.X σ) :
    ∃ g ∈ K, 1/2 ≤ ‖⟪u,D.ρ σ g u⟫_ℂ - 1‖ := by
  have hm : D.μ.real K = 1 := by rw [Measure.real,mass,ENNReal.toReal_one]
  have zero : levelAverage D K hc σ u = 0 := by
    by_contra h
    have hp : 0 < Module.finrank ℂ (invariantSpace D K σ) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨_,level_mem D K hc σ u⟩,fun e => h (congrArg Subtype.val e)⟩
    exact (ne_of_gt hp) dim
  change (D.μ.real K)⁻¹ • (∫ g in K, D.ρ σ g u ∂D.μ) = 0 at zero
  rw [hm,inv_one,one_smul] at zero
  let b := fun g => ⟪u,D.ρ σ g u⟫_ℂ
  have hb : Continuous b := continuous_const.inner (D.cont σ u)
  have vanish : (∫ g in K, b g ∂D.μ) = 0 := by
    unfold b
    rw [integral_inner (𝕜:=ℂ) ((D.cont σ u).continuousOn.integrableOn_compact hc) u,
      zero,inner_zero_right]
  have fin : D.μ K < ⊤ := mass.trans_lt ENNReal.one_lt_top
  have hi : IntegrableOn (fun _ => (1 : ℂ)) K D.μ := integrableOn_const.mpr (Or.inr fin)
  by_contra! h
  have bound := norm_setIntegral_le_of_norm_le_const
    (f:=fun g => b g - 1) (C:=1/2) fin (fun g hg => (h g hg).le)
  rw [integral_sub (hb.continuousOn.integrableOn_compact hc) hi,
    vanish,setIntegral_const,hm,one_smul] at bound
  norm_num at bound

attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

/-- The inserts stay in the all-integral part of the restricted product.
At each fixed coordinate they are eventually the identity. -/
theorem harmonic_integral_insert_tendsto (g : ∀ w : P, LocalPGL (fieldAt w))
    (hg : ∀ w, g w ∈ unitAt w) :
    Tendsto (fun w => ttFiniteInsert w (g w)) cofinite (𝓝 1) := by
  have mem (w j : P) : ttFiniteInsert w (g w) j ∈ unitAt j := by
    by_cases h : j = w
    · subst j
      rw [tt_finsert_same]
      exact hg w
    rw [tt_finsert_other _ _ h]
    exact (integralPGL (fieldAt j)).one_mem
  let f := fun w (j : P) => (⟨ttFiniteInsert w (g w) j,mem w j⟩ : ↥(unitAt j))
  let e := fun j : P => (⟨1,(integralPGL (fieldAt j)).one_mem⟩ : ↥(unitAt j))
  have ht : Tendsto f cofinite (𝓝 e) := by
    apply tendsto_pi_nhds.mpr
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_cofinite_ne j] with w hw
    exact Subtype.ext (tt_finsert_other w j hw.symm (g w)).symm
  exact (RestrictedProduct.isEmbedding_structureMap
    (R:=fun w : P => LocalPGL (fieldAt w)) (A:=unitAt) (𝓕:=cofinite)).continuous.tendsto e
    |>.comp ht

/-- The normalized old vector is a unit even before deciding whether
its conductor exponent vanishes. -/
theorem harmonic_reference_unit (w : P) (T : HarmonicKirillovData w)
    (B : MixedFamily w (harmonicKirillovPlace w T)) (σ : (harmonicKirillovPlace w T).D.Ω) :
    ‖harmonicGoodUnit w T B σ‖ = 1 := by
  have ne := (harmonic_new_line w (harmonicKirillovPlace w T) B σ _ rfl).1
  rw [harmonicGoodUnit,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]

/-- Select the identity at a spherical place and a witness to the
level-zero coefficient gap at a ramified place. -/
theorem harmonic_reference_gap (w : P) (T : HarmonicKirillovData w)
    (B : MixedFamily w (harmonicKirillovPlace w T)) (σ : (harmonicKirillovPlace w T).D.Ω) :
    let u := harmonicGoodUnit w T B σ
    ∃ g ∈ unitAt w, (B.label σ).1 ≠ 0 →
      1/2 ≤ ‖⟪u,(harmonicKirillovPlace w T).D.ρ σ g u⟫_ℂ - 1‖ := by
  intro u
  by_cases h : (B.label σ).1 = 0
  · exact ⟨1,(integralPGL (fieldAt w)).one_mem,fun hn => (hn h).elim⟩
  letI := B.family.finite 0 σ
  have dim : Module.finrank ℂ
      (invariantSpace (harmonicKirillovPlace w T).D (B.family.levels 0) σ) = 0 := by
    rw [B.family.dim]
    omega
  obtain ⟨g,hg,gap⟩ := harmonic_level_coefficient_gap (harmonicKirillovPlace w T).D
    (B.family.levels 0) (B.family.compact 0) (harmonic_kirillov_mass w T B) σ dim u
  refine ⟨g,?_,fun _ => gap⟩
  rw [← harmonic_kirillov_level w T B]
  exact hg

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_haar trace_product_right
variable [IsTotallyReal F] [Countable F]
local notation "v₀" => harmonicMonomials (false,0)
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    {ι : Type}
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "H₀" => Lp ℂ 2 Ω
variable (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "R" => traceRight m η

set_option quotPrecheck false
local notation "d₀" => (fun i w => (M₀ w).D.ρ (x w i))
local notation "u₀" => (fun i w => harmonicGoodUnit w (Y w) (D₀ w) (x w i))

variable (Z : ι → Type) [∀ i, NormedAddCommGroup (Z i)]
  [∀ i, InnerProductSpace ℂ (Z i)]
  (π : ∀ i, TraceGroup F → Z i ≃ₗᵢ[ℂ] Z i)
  (e : ∀ i, Z i →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) η))
  (A : ℕ → InfinitePlace F → RealPGL → ℓ²(Bool × ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Bool × ℕ, ℂ))

/-- Finite ramification for every admitted summand, without any
finite-dimensionality or continuous-representative hypothesis on the level space. -/
theorem harmonic_ambient_ramification
    (inter : ∀ i g (v : Z i), R g (e i v) = e i (π i g v))
    (act : ∀ k j, HarmonicMonomialAction (n₀ k j) (A k j))
    (ht : harmonicAmbientInput E η Y x H D₀ Q Z π e A) :
    ∀ k i, adm k i → {w | ((D₀ w).label (x w i)).1 ≠ 0}.Finite := by
  intro k i ok
  obtain ⟨t,pair,equiv,_⟩ := ht k i ok
  let u := u₀ i
  let c := fun _ : InfinitePlace F => v₀
  let v := e i (t u c)
  have hu : ∀ᶠ w in cofinite, u w = u₀ i w := Eventually.of_forall fun _ => rfl
  have un (w) : ⟪u w,u w⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,show ‖u w‖ = 1 from
      harmonic_reference_unit w (Y w) (D₀ w) (x w i)]
    simp
  have arch : (∏ j, ⟪c j,c j⟫_ℂ) = 1 := by
    apply prod_eq_one
    intro j _
    change ⟪v₀,v₀⟫_ℂ = 1
    rw [orthonormal_iff_ite.mp harmonicMonomials.orthonormal,if_pos rfl]
  have hv : ⟪v,v⟫_ℂ = 1 := by
    unfold v
    rw [(e i).inner_map_map,pair _ _ _ _ hu hu,arch]
    simp [un]
  choose g mem gap using fun w => harmonic_reference_gap w (Y w) (D₀ w) (x w i)
  let a := fun w => ((ttFiniteInsert w (g w),1) : TraceGroup F)
  have ha : Tendsto a cofinite (𝓝 1) :=
    (harmonic_integral_insert_tendsto g mem).prodMk_nhds tendsto_const_nhds
  have coeff (w : P) : ⟪v,R (a w) v⟫_ℂ = ⟪u w,d₀ i w (g w) (u w)⟫_ℂ := by
    let y := fun j => d₀ i j (ttFiniteInsert w (g w) j) (u j)
    have off (j : P) (hj : j ≠ w) : y j = u j := by
      unfold y
      rw [tt_finsert_other _ _ hj]
      apply ((M₀ j).D.ρ (x j i) 1).injective
      rw [← (M₀ j).D.rep,one_mul]
    have hy : ∀ᶠ j in cofinite, y j = u₀ i j := by
      filter_upwards [eventually_cofinite_ne w] with j hj
      exact off j hj
    have fixed : (fun j => A k j ((a w).2 j) (c j)) = c := by
      funext j
      change A k j 1 (c j) = c j
      apply (A k j 1).injective
      rw [← (act k j).rep,one_mul]
    unfold v
    rw [inter,equiv _ _ _ hu,fixed,(e i).inner_map_map]
    change ⟪t u c,t y c⟫_ℂ = _
    have other (j : P) (hj : j ≠ w) : ⟪u j,y j⟫_ℂ = 1 := by
      rw [off j hj,un j]
    rw [pair _ _ _ _ hu hy,arch,mul_one,
      finprod_eq_single (fun j => ⟪u j,y j⟫_ℂ) w other]
    change ⟪u w,y w⟫_ℂ = _
    unfold y
    rw [tt_finsert_same]
  have cont : Continuous (fun b => ⟪v,R b v⟫_ℂ) :=
    continuous_const.inner (traceRight_continuous m η v)
  have lim : Tendsto (fun w => ⟪v,R (a w) v⟫_ℂ) cofinite (𝓝 1) := by
    simpa only [Function.comp_def,traceRight_one,hv] using (cont.tendsto 1).comp ha
  have away : ∀ᶠ w in cofinite, ((D₀ w).label (x w i)).1 = 0 := by
    filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp lim).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with w hw
    rw [coeff w] at hw
    exact Classical.byContradiction fun h => (not_lt_of_ge (gap w h)) hw
  exact Filter.eventually_cofinite.mp away

end QuadraticTwists.Hilbert.Hecke
