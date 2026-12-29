import HilbertTTPrincipalClosure
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# §24, lines 5439–5440. The degree-one tail from a Jacquet quotient

Use algebraic Borel coinvariants of a local slice inside the actual
representation. A nonzero quotient furnishes a separating family of
translated functionals by irreducibility. Apply them only to finite
sums, using the principal series calculation of WW-F604. The
one-step test only needs unipotent differences and a single diagonal
uniformizer. Propagate by compact projection as in WW-F612 and by
the external factorization and cyclicity of WW-F542.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsLocalRing MeasureTheory Finset Filter Topology
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical Multiplicative
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 80000
attribute [local instance] localMeas localBorel localProper projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
  sphericalHaar_finite
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "G" => LocalPGL K
local notation "U" => unitAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "v₀" => (Valued.v : Valuation K ℤₘ₀)
local notation "D" => (fun y : Kˣ => localClass (mellinUnit y))
local notation "N" => (fun x : K => localClass (axisUnit x))
local notation "μ₀" => localPGLHaar w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "κ" => (O ⧸ maximalIdeal O)
local notation "π₀" => Ideal.Quotient.mk (maximalIdeal O)

section Local
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable (α : ℂˣ) (ρ : LocalPGL (fieldAt w) → (X ≃ₗᵢ[ℂ] X)) (V : Submodule ℂ X)

def ttJacquetRelations : Submodule ℂ X :=
  Submodule.span ℂ {x | ∃ z ∈ V, ∃ (t : K) (y : Kˣ) (n : ℤ), v₀ y.val = ttVal n ∧
    x = ρ (N t * D y) z - ((α:ℂ)/(Real.sqrt q:ℂ))^n • z}

variable (rep : ∀ g h x, ρ (g*h) x = ρ g (ρ h x))
    (inv : ∀ g, ∀ z ∈ V, ρ g z ∈ V)
    (irr : ∀ W : Submodule ℂ X, W ≤ V → W ≠ ⊥ → (∀ g, ∀ z ∈ W, ρ g z ∈ W) → W = V)
    (coin : ¬ V ≤ ttJacquetRelations w α ρ V)

omit [CompleteSpace X] in
include rep inv irr coin in
theorem tt_jacquet_separate :
    ∃ l : X →ₗ[ℂ] ℂ,
      (∀ z ∈ V, (∀ g, l (ρ g z) = 0) → z = 0) ∧
      ∀ z ∈ V, (∀ k ∈ U, ρ k z = z) → ∀ g, l (ρ g z) = l z * ttPrincipal w α g := by
  obtain ⟨v,hv,hne⟩ := Set.not_subset.mp (show ¬ (V : Set X) ⊆ _ from coin)
  obtain ⟨l,hl,hker⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hne inferInstance
  refine ⟨l,?_,?_⟩
  · intro z hz hh
    let W := V ⊓ ⨅ g, LinearMap.ker (l.comp (ρ g).toLinearEquiv.toLinearMap)
    have mem (x : X) : x ∈ W ↔ x ∈ V ∧ ∀ g, l (ρ g x) = 0 := by
      simp only [W,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker]
      rfl
    have stab (g : G) (x : X) (hx : x ∈ W) : ρ g x ∈ W := by
      obtain ⟨h1,h2⟩ := (mem x).mp hx
      exact (mem _).mpr ⟨inv g x h1,fun a => by rw [← rep]; exact h2 _⟩
    by_contra hn
    have eq := irr W inf_le_left (by
      intro e
      have h := (mem z).mpr ⟨hz,hh⟩
      rw [e] at h
      exact hn h) stab
    have h := ((mem v).mp (eq.symm ▸ hv)).2 1
    have e : ρ 1 v = v := (ρ 1).injective (by rw [← rep,one_mul])
    exact hl (e ▸ h)
  intro z hz fix g
  obtain ⟨n,h⟩ := tt_principal_cell w g
  rw [tt_principal_cell_value w α g n h]
  obtain ⟨k,hk,t,y,he,hy⟩ := h
  have hs : ρ (N t * D y) z - ((α:ℂ)/(Real.sqrt q:ℂ))^n • z ∈ ttJacquetRelations w α ρ V :=
    Submodule.subset_span ⟨z,hz,t,y,n,hy,rfl⟩
  have hb := Submodule.mem_map_of_mem (f:=l) hs
  rw [hker,Submodule.mem_bot,map_sub,map_smul,smul_eq_mul,sub_eq_zero,← he,rep,fix k hk] at hb
  exact hb.trans (mul_comm _ _)

include rep inv irr coin in
theorem tt_jacquet_eigen (ha : ‖(α:ℂ)‖ = 1) (z : X) (hz : z ∈ V)
    (fix : ∀ k ∈ U, ρ k z = z) :
    (∫ y in sphericalSet w 1, ρ (pglAtHomeo w y) z ∂sphericalHaar w) =
      ((Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ)) • z := by
  obtain ⟨l,sep,ev⟩ := tt_jacquet_separate w α ρ V rep inv irr coin
  have hq : 1 < Ideal.absNorm w.maximalIdeal.asIdeal := one_lt_absNorm w.maximalIdeal
  haveI : Finite κ := Nat.finite_of_card_ne_zero (by
    rw [completion_card]
    exact (zero_lt_one.trans hq).ne')
  letI := Fintype.ofFinite κ
  choose lift hl using (show Function.Surjective π₀ from Ideal.Quotient.mk_surjective)
  obtain ⟨a,ha'⟩ := completion_generator w.maximalIdeal
  have hne : (a:K) ≠ 0 := (Valuation.ne_zero_iff _).mp (ha'.trans_ne WithZero.coe_ne_zero)
  let p := Units.mk0 (a:K) hne
  have hp : p ∈ ttLayer v₀ 1 := ha'
  rw [sphericalHaar,(pglAtHomeo w).symm.measurableEmbedding.setIntegral_map]
  simp only [Homeomorph.apply_symm_apply]
  rw [tt_principal_sum w p hp lift hl _ (by intro g k hk; rw [rep,fix k hk]),← sub_eq_zero]
  apply sep
  · exact V.sub_mem (V.add_mem (inv _ _ hz) (V.sum_mem fun _ _ => inv _ _ hz)) (V.smul_mem _ hz)
  intro g
  have he := tt_principal_eigen w α ha g
  rw [tt_principal_sum w p hp lift hl _ (by
    intro x k hk
    rw [← mul_assoc,tt_principal_right w α _ k hk])] at he
  simp only [map_sub,map_add,map_sum,map_smul,← rep,ev z hz fix,smul_eq_mul]
  rw [← Finset.mul_sum,← mul_add,he]
  ring


/- Only the additive subgroup and one uniformizer are used in this
test. No unit character or higher diagonal relations are assumed. -/
def ttJacquetSteps (p : Kˣ) : Submodule ℂ X :=
  Submodule.span ℂ {x | ∃ z ∈ V,
    (∃ t : K, x = ρ (N t) z - z) ∨ x = ρ (D p) z - ((α:ℂ)/(Real.sqrt q:ℂ)) • z}

omit [CompleteSpace X] in
include rep inv irr in
theorem tt_jacquet_steps (z : X) (hz : z ∈ V) (fix : ∀ k ∈ U, ρ k z = z)
    (p : Kˣ) (hp : p ∈ ttLayer v₀ 1) (nz : z ∉ ttJacquetSteps w α ρ V p) :
    ¬ V ≤ ttJacquetRelations w α ρ V := by
  obtain ⟨l,hl,hker⟩ := Submodule.exists_dual_map_eq_bot_of_nmem nz inferInstance
  let c := (α:ℂ)/(Real.sqrt q:ℂ)
  have hq : 0 < q := by exact_mod_cast (zero_lt_one.trans (one_lt_absNorm w.maximalIdeal))
  have hc : c ≠ 0 := div_ne_zero α.ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne')
  have van (x : X) (hx : x ∈ ttJacquetSteps w α ρ V p) : l x = 0 := by
    have h := Submodule.mem_map_of_mem (f:=l) hx
    rwa [hker,Submodule.mem_bot] at h
  let f := fun g => l (ρ g z)
  have fr (g k : G) (hk : k ∈ U) : f (g*k) = f g := by
    simp only [f,rep,fix k hk]
  have step (n : ℤ) : f (D (p^(n+1))) = c * f (D (p^n)) := by
    have h := van (ρ (D p) (ρ (D (p^n)) z) - c • ρ (D (p^n)) z)
      (Submodule.subset_span ⟨_,inv _ z hz,Or.inr rfl⟩)
    rw [map_sub,map_smul,sub_eq_zero,← rep,tt_spherical_mul,← zpow_one_add,add_comm (1:ℤ)] at h
    exact h
  have power (n : ℤ) : f (D (p^n)) = l z * c^n := by
    refine Int.induction_on n ?_ ?_ ?_
    · simp only [f,zpow_zero,mixed_mellin_one,map_one,fix 1 (Subgroup.one_mem _),mul_one]
    · intro i hi
      rw [step,hi,zpow_add₀ hc,zpow_one]
      ring
    intro i hi
    apply mul_left_cancel₀ hc
    rw [← step,sub_add_cancel,hi,zpow_sub₀ hc,zpow_one]
    field_simp
    ring
  have fv (g : G) : f g = l z * ttPrincipal w α g := by
    obtain ⟨n,h⟩ := tt_principal_cell w g
    rw [tt_principal_cell_value w α g n h]
    obtain ⟨k,hk,t,y,he,hy⟩ := h
    rw [← fr g k hk,he]
    have h := van (ρ (N t) (ρ (D y) z) - ρ (D y) z)
      (Submodule.subset_span ⟨_,inv _ z hz,Or.inl ⟨t,rfl⟩⟩)
    rw [map_sub,sub_eq_zero,← rep] at h
    have e : f (D y) = f (D (p^n)) :=
      mixed_shift_same w f fr n y _ hy (tt_spherical_power w p hp n)
    exact h.trans (e.trans (power n))
  let M := Submodule.span ℂ (Set.range fun g => ρ g z)
  have eq : M = V := by
    apply irr
    · exact Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact inv g z hz)
    · intro e
      have h : z ∈ M := Submodule.subset_span ⟨1,fix 1 (Subgroup.one_mem _)⟩
      rw [e,Submodule.mem_bot] at h
      exact nz (h.symm ▸ Submodule.zero_mem _)
    intro g
    suffices M ≤ M.comap (ρ g).toLinearEquiv.toLinearMap from fun _ hx => this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Submodule.subset_span ⟨g*a,rep g a z⟩
  have sub : ttJacquetRelations w α ρ V ≤ LinearMap.ker l := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,t,y,n,hy,rfl⟩
    rw [← eq] at hx
    apply LinearMap.mem_ker.mpr
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero]
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g,rfl⟩ := hx
      rw [← rep]
      change f _ = _ * f g
      rw [fv,fv,tt_principal_left w α t y n hy]
      ring
    | zero => simp
    | add a b _ _ ha hb => rw [map_add,map_add,map_add,ha,hb,mul_add]
    | smul a x _ ih => rw [map_smul,map_smul,map_smul,ih,smul_eq_mul,smul_eq_mul,mul_left_comm]
  exact fun hs => hl (sub (hs hz))

include inv in
theorem tt_jacquet_average (z : X) (hz : z ∈ V)
    (sm : IsLocallyConstant (fun g => ρ g z)) :
    (∫ g in U, ρ g z ∂μ₀) ∈ V := by
  let A := integralPGL K
  letI : CompactSpace A := isCompact_iff_compactSpace.mp (integralPGL_compact w)
  let b := fun g : A => ρ g.val z
  have hb : IsLocallyConstant b := sm.comp_continuous continuous_subtype_val
  let M := Submodule.span ℂ (Set.range b)
  letI : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ hb.range_finite
  have sub : M ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact inv _ _ hz
  have cv : Convex ℝ (M : Set X) := (M.restrictScalars ℝ).convex
  have h0 : μ₀ U ≠ 0 := (localPGLHaar_unit w).trans_ne one_ne_zero
  have ha := cv.set_average_mem M.closed_of_finiteDimensional h0
    (integralPGL_compact w).measure_lt_top.ne
    (f:=fun g => ρ g z)
    (ae_restrict_of_forall_mem (integralPGL_open w).measurableSet fun g hg =>
      Submodule.subset_span (show ρ g z ∈ Set.range b from ⟨⟨g,hg⟩,rfl⟩))
    (sm.continuous.continuousOn.integrableOn_compact (integralPGL_compact w))
  rw [setAverage_eq,Measure.real,localPGLHaar_unit,ENNReal.toReal_one,inv_one,one_smul] at ha
  exact sub ha

/- Propagate from a single locally smooth vector via commuting
isometries. No continuity of the Jacquet functional is necessary. -/
include rep inv irr coin in
theorem tt_jacquet_closed (ha : ‖(α:ℂ)‖ = 1) (hc : ∀ z, Continuous (fun g => ρ g z))
    (z : X) (hz : z ∈ V) (sm : IsLocallyConstant (fun g => ρ g z))
    (v : X) (fix : ∀ k ∈ U, ρ k v = v)
    (mem : v ∈ (Submodule.span ℂ {x | ∃ T : X ≃ₗᵢ[ℂ] X,
      (∀ g y, ρ g (T y) = T (ρ g y)) ∧ ∃ h, T (ρ h z) = x}).topologicalClosure) :
    (∫ y in sphericalSet w 1, ρ (pglAtHomeo w y) v ∂sphericalHaar w) =
      ((Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ)) • v := by
  obtain ⟨P,hP⟩ := tt_compact_orbit_operator μ₀ U (integralPGL_compact w) ρ hc
  letI : T2Space (ProjectiveAt w) := (pglAtHomeo w).isEmbedding.t2Space
  obtain ⟨B,hB⟩ := tt_compact_orbit_operator (sphericalHaar w) (sphericalSet w 1)
    (spherical_set_compact w 1) (fun y => ρ (pglAtHomeo w y))
    (fun x => (hc x).comp (pglAtHomeo w).continuous)
  let c := (Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ)
  let L := B.comp P - c • P
  have pv : P v = v := by
    rw [hP,setIntegral_congr_fun (integralPGL_open w).measurableSet (g:=fun _ => v) fix,
      setIntegral_const,Measure.real,localPGLHaar_unit,ENNReal.toReal_one,one_smul]
  suffices h : v ∈ LinearMap.ker L.toLinearMap by
    change B (P v) - c • P v = 0 at h
    rw [pv,sub_eq_zero,hB] at h
    exact h
  refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker L) mem
  apply Submodule.span_le.mpr
  rintro _ ⟨T,comm,h,rfl⟩
  have loc : IsLocallyConstant (fun g => ρ g (ρ h z)) := by
    simp_rw [← rep]
    exact sm.comp_continuous (continuous_id.mul continuous_const)
  have hp : P (ρ h z) ∈ V := by
    rw [hP]
    exact tt_jacquet_average w ρ V inv _ (inv h z hz) loc
  have hf (k : G) (hk : k ∈ U) : ρ k (P (ρ h z)) = P (ρ h z) := by
    rw [hP]
    exact tt_principal_average_fixed μ₀ (integralPGL K) (integralPGL_open w).measurableSet ρ rep _ k hk
  have eq : B (P (ρ h z)) = c • P (ρ h z) := by
    rw [hB]
    exact tt_jacquet_eigen w α ρ V rep inv irr coin ha _ hp hf
  have pc (x : X) : P (T x) = T (P x) := by
    rw [hP,hP]
    simp_rw [comm]
    exact T.toContinuousLinearEquiv.integral_comp_comm (fun g => ρ g x)
  have bc (x : X) : B (T x) = T (B x) := by
    rw [hB,hB]
    simp_rw [comm]
    exact T.toContinuousLinearEquiv.integral_comp_comm (fun y => ρ (pglAtHomeo w y) x)
  change B (P (T (ρ h z))) - c • P (T (ρ h z)) = 0
  rw [pc,bc,eq,map_smul,sub_self]

end Local

section Packet
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
variable [Countable F] [IsTotallyReal F]
local notation "m₀" => finitePGLHaar F
variable (η : InfinitePlace F → Measure RealPGL) [∀ v, (η v).IsHaarMeasure]
local notation "H₀" => Lp ℂ 2 (traceVolume m₀ η)
local notation "R₀" => traceRight (finitePGLHaar F) η
local notation "J" => (fun g : G => ((ttFiniteInsert w g,1) : TraceGroup F))

def ttJacquetSlice (α : ℂˣ) (Q : Submodule ℂ H₀) : Prop :=
  ∃ V : Submodule ℂ H₀,
    (∀ g, ∀ z ∈ V, R₀ (J g) z ∈ V) ∧
    (∀ W : Submodule ℂ H₀, W ≤ V → W ≠ ⊥ → (∀ g, ∀ z ∈ W, R₀ (J g) z ∈ W) → W = V) ∧
    ∃ z ∈ Q, z ∈ V ∧ (∀ k ∈ U, R₀ (J k) z = z) ∧
      ∃ p ∈ ttLayer v₀ 1, z ∉ ttJacquetSteps w α (fun g => R₀ (J g)) V p

set_option maxHeartbeats 1800000 in
theorem tt_jacquet_summand (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1)
    (Q : Submodule ℂ H₀) (hq : IsClosed (Q : Set H₀))
    (iq : ∀ x, ∀ z ∈ Q, R₀ x z ∈ Q)
    (irr : ∀ W : Submodule ℂ H₀, W ≤ Q → W ≠ ⊥ → IsClosed (W : Set H₀) →
      (∀ x, ∀ z ∈ W, R₀ x z ∈ W) → W = Q)
    (hit : ttJacquetSlice w η α Q)
    (v : H₀) (hv : v ∈ Q) (fix : ∀ k ∈ U, R₀ (J k) v = v) :
    (∫ y in sphericalSet w 1, R₀ (J (pglAtHomeo w y)) v ∂sphericalHaar w) =
      ((Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ)) • v := by
  obtain ⟨V,inv,ir,z,hz,hV,fz,p,hp,nz⟩ := hit
  have mul (g h : G) : J (g*h) = J g * J h := by
    refine Prod.ext (Subtype.ext (funext fun a => ?_)) (one_mul _).symm
    change ttFiniteInsert w (g*h) a = ttFiniteInsert w g a * ttFiniteInsert w h a
    by_cases e : a = w
    · subst a; simp only [tt_finsert_same]
    simp only [tt_finsert_other _ _ e,one_mul]
  let ρ := fun g => R₀ (J g)
  have rep (g h : G) (x : H₀) : ρ (g*h) x = ρ g (ρ h x) := by
    unfold ρ
    exact (congrArg (fun u => R₀ u x) (mul g h)).trans (traceRight_mul _ _ _ _ _)
  have sm : IsLocallyConstant (fun g => ρ g z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have ht : Tendsto (fun y => g⁻¹*y) (𝓝 g) (𝓝 1) := by
      simpa using ((continuous_const.mul continuous_id) : Continuous (fun y => g⁻¹*y)).tendsto g
    filter_upwards [ht.eventually ((integralPGL_open w).mem_nhds (integralPGL K).one_mem)] with y hy
    exact (congrArg (fun a => ρ a z) (mul_inv_cancel_left g y).symm).trans
      ((rep _ _ z).trans (congrArg (ρ g) (fz _ hy)))
  have coin := tt_jacquet_steps w α ρ V rep inv ir z hV fz p hp nz
  refine tt_jacquet_closed w α ρ V rep inv ir coin ha
    (fun x => (traceRight_continuous m₀ η x).comp ((tt_good_insert_continuous w).prodMk continuous_const))
    z hV sm v fix ?_
  have hn : z ≠ 0 := by
    intro e
    exact nz (e.symm ▸ Submodule.zero_mem _)
  rw [← harmonic_cyclic m₀ η Q hq iq irr z hz hn] at hv
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_) hv
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,m,hy,rfl⟩ := harmonic_external_factor w x
  refine ⟨R₀ y,?_,pglAtHomeo w (projAt w m),(traceRight_mul m₀ η y (harmonicInsert w m) z).symm⟩
  intro g t
  obtain ⟨a,rfl⟩ := pglAt_surj w g
  change R₀ (harmonicInsert w a) (R₀ y t) = R₀ y (R₀ (harmonicInsert w a) t)
  rw [← traceRight_mul,← traceRight_mul,harmonic_external_commute w y hy]

variable (E : Finset (FinitePlace F))
    (L : ∀ j ∈ E, TracePlace j (mixedTraceChar j) (localExponent (differentIdeal ℤ (𝓞 F)) j))
    (A : WWLevelData E mixedTraceChar L)

set_option maxHeartbeats 1500000 in
theorem tt_jacquet_tail {ι : Type} {cusp : Submodule ℂ H₀} (p : Finset ι) (B : ℝ)
    (vec : ι → KLFixed η cusp (wwLevelIdeal E A.R))
    (sat : ι → FinitePlace F → ℂˣ)
    (ha : ∀ i ∈ p, ∀ j : FinitePlace F, j ∉ E → ‖(sat i j:ℂ)‖ = 1)
    (Q : ι → Submodule ℂ H₀) (hq : ∀ i ∈ p, IsClosed (Q i : Set H₀))
    (iq : ∀ i ∈ p, ∀ x, ∀ z ∈ Q i, R₀ x z ∈ Q i)
    (irr : ∀ i ∈ p, ∀ W : Submodule ℂ H₀, W ≤ Q i → W ≠ ⊥ → IsClosed (W : Set H₀) →
      (∀ x, ∀ z ∈ W, R₀ x z ∈ W) → W = Q i)
    (mem : ∀ i ∈ p, (vec i).val ∈ Q i)
    (hit : ∀ i ∈ p, ∀ j : FinitePlace F, j ∉ E → B < (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ) →
      ttJacquetSlice j η (sat i j) (Q i)) :
    ∀ i ∈ p, ∀ j : FinitePlace F, j ∉ E → B < (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ) →
      (∫ y in sphericalSet j 1,
        R₀ (ttFiniteInsert j (pglAtHomeo j y),1) (vec i).val ∂sphericalHaar j) =
      ((Real.sqrt (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ):ℂ) *
        ((2*(sat i j:ℂ).re:ℝ):ℂ)) • (vec i).val := by
  intro i hi j hj hb
  refine tt_jacquet_summand j η (sat i j) (ha i hi j hj) (Q i) (hq i hi) (iq i hi)
    (irr i hi) (hit i hi j hj hb) _ (mem i hi) ?_
  intro k hk
  apply tt_omitted_fixed η E L A (vec i)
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
