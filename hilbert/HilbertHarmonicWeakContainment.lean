import HilbertHarmonicCompatibleMass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# §23, v1 lines 5317–5332. From weak containment to the regular form

Take weak containment in the compact approximation convention of
Bekka, de la Harpe and Valette, Definition F.1.1. Approximate the regular
vectors by smooth compact vectors and pair their coefficients against
the test using the same left convolution convention as WW-F582.
The density proof adapts Mathlib’s MemLp.induction_dense approach
to compact open indicators in a totally disconnected group.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter Topology Finset NumberField
open scoped Classical ComplexConjugate ENNReal NNReal
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable (D : TestDual)
local notation "H" => Lp ℂ 2 D.μ

section Density
variable [LocallyCompactSpace D.G] [TotallyDisconnectedSpace D.G]

theorem harmonic_compact_clopen {X : Type} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] {K U : Set X} (hk : IsCompact K) (ho : IsOpen U)
    (hs : K ⊆ U) : ∃ V, IsCompact V ∧ IsClopen V ∧ K ⊆ V ∧ V ⊆ U := by
  obtain ⟨L,hL,hkL⟩ := exists_compact_superset hk
  let T := U ∩ interior L
  have ht : IsOpen T := ho.inter isOpen_interior
  have h : K ⊆ T := Set.subset_inter hs hkL
  let I := {V : Set X // IsClopen V ∧ V ⊆ T}
  have cov : K ⊆ ⋃ i : I, i.val := by
    intro x hx
    obtain ⟨V,hV,hxV,hVT⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp
      (ht.mem_nhds (h hx))
    exact Set.mem_iUnion.mpr ⟨⟨V,hV,hVT⟩,hxV⟩
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun i : I => i.val)
    (fun i => i.property.1.isOpen) cov
  have hcl : IsClopen (⋃ i ∈ s, i.val) := isClopen_biUnion_finset fun i _ => i.property.1
  have sub : (⋃ i ∈ s, i.val) ⊆ T := Set.iUnion₂_subset fun i _ => i.property.2
  exact ⟨_,hL.of_isClosed_subset hcl.isClosed (fun _ hx => interior_subset (sub hx).2),
    hcl,hs,fun _ hx => (sub hx).1⟩

variable [D.μ.Regular]

theorem harmonic_smooth_indicator (c : ℂ) {t : Set D.G} (ht : MeasurableSet t)
    (hm : D.μ t < ∞) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ g, eLpNorm (g - t.indicator (fun _ => c)) 2 D.μ ≤ ε ∧ SmoothTest D g := by
  obtain ⟨η,hη,hs⟩ := exists_eLpNorm_indicator_le (μ:=D.μ) (p:=2) (by norm_num) c he
  have hp : (0 : ℝ≥0∞) < (η:ℝ≥0∞) / 2 := ENNReal.div_pos (ENNReal.coe_pos.mpr hη).ne' (by simp)
  obtain ⟨K,hKt,hK,_,hmK⟩ := ht.exists_isCompact_isClosed_diff_lt hm.ne hp.ne'
  obtain ⟨U,htU,hU,_,hmU⟩ := ht.exists_isOpen_diff_lt hm.ne hp.ne'
  obtain ⟨V,hV,hcl,hKV,hVU⟩ := harmonic_compact_clopen hK hU (hKt.trans htU)
  have small : D.μ (U \ K) ≤ η := by
    refine (measure_mono (show U \ K ⊆ (U \ t) ∪ (t \ K) from ?_)).trans
      ((measure_union_le _ _).trans ((add_le_add hmU.le hmK.le).trans_eq (ENNReal.add_halves _)))
    intro x hx
    by_cases h : x ∈ t
    · exact Or.inr ⟨h,hx.2⟩
    exact Or.inl ⟨hx.1,h⟩
  refine ⟨V.indicator (fun _ => c),?_,?_,HasCompactSupport.intro hV fun x hx =>
    Set.indicator_of_not_mem hx _⟩
  · refine le_trans (eLpNorm_mono ?_) (hs _ small)
    intro x
    by_cases h : x ∈ K
    · simp [hKV h,hKt h]
    by_cases h' : x ∈ U
    · by_cases a : x ∈ V <;> by_cases b : x ∈ t <;> simp [a,b,h,h']
    simp [mt (@htU x) h',mt (@hVU x) h']
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases h : x ∈ V
  · filter_upwards [hcl.isOpen.mem_nhds h] with y hy
    simp [h,hy]
  filter_upwards [hcl.isClosed.isOpen_compl.mem_nhds (show x ∈ Vᶜ from h)] with y hy
  simp [h,show y ∉ V from hy]

theorem harmonic_smooth_dense (u : H) {ε : ℝ} (he : 0 < ε) :
    ∃ (g : D.G → ℂ) (_hg : SmoothTest D g) (v : H), v =ᵐ[D.μ] g ∧ ‖u - v‖ < ε := by
  obtain ⟨g,he',hg⟩ := (Lp.memLp u).induction_dense (by norm_num) (SmoothTest D)
    (fun c _ ht hm _ h => harmonic_smooth_indicator D c ht hm h)
    (fun _ _ ha hb => ⟨ha.1.add hb.1,ha.2.add hb.2⟩)
    (fun _ ha => ha.1.continuous.aestronglyMeasurable)
    (ENNReal.ofReal_pos.mpr (half_pos he)).ne'
  have hi : MemLp g 2 D.μ := hg.1.continuous.memLp_of_hasCompactSupport hg.2
  refine ⟨g,hg,hi.toLp g,hi.coeFn_toLp,?_⟩
  rw [← dist_eq_norm,Lp.dist_def,eLpNorm_congr_ae (show (⇑u - ⇑(hi.toLp g)) =ᵐ[D.μ]
    (⇑u - g) from EventuallyEq.rfl.sub hi.coeFn_toLp)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he').trans_lt
    (by rw [ENNReal.toReal_ofReal (half_pos he).le]; exact half_lt_self he)

end Density

def harmonicRegCoeff (u : H) (z : D.G) :=
  inner (𝕜:=ℂ) u (Lp.compMeasurePreserving _ (measurePreserving_mul_left D.μ z⁻¹) u)

/-- Diagonal coefficients of the left regular representation. The
approximating vectors may be arbitrary elements of the Hilbert space. -/
def harmonicFell (σ : D.Ω) : Prop :=
  ∀ (v : D.X σ) (K : Set D.G), IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (u : Fin n → H), ∀ z ∈ K,
      ‖inner (𝕜:=ℂ) v (D.ρ σ z v) - ∑ j, harmonicRegCoeff D (u j) z‖ < ε

theorem harmonic_reg_estimate (u v : H) (z : D.G) :
    ‖harmonicRegCoeff D u z - harmonicRegCoeff D v z‖ ≤ ‖u-v‖ * (‖u‖ + ‖v‖) := by
  let T := Lp.compMeasurePreserving (E:=ℂ) (p:=2) _ (measurePreserving_mul_left D.μ z⁻¹)
  have ht (x : H) : ‖T x‖ = ‖x‖ := Lp.norm_compMeasurePreserving _ _
  have e : harmonicRegCoeff D u z - harmonicRegCoeff D v z =
      inner (𝕜:=ℂ) (u-v) (T u) + inner (𝕜:=ℂ) v (T (u-v)) := by
    rw [map_sub,inner_sub_right,inner_sub_left,sub_add_sub_cancel]
    rfl
  rw [e,mul_add,mul_comm _ ‖v‖]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_inner_le_norm _ _).trans_eq (by rw [ht])
  · exact (norm_inner_le_norm _ _).trans_eq (by rw [ht])

theorem harmonic_reg_smooth [LocallyCompactSpace D.G] [TotallyDisconnectedSpace D.G] [D.μ.Regular]
    (u : H) {ε : ℝ} (he : 0 < ε) :
    ∃ (v : H) (g : D.G → ℂ), SmoothTest D g ∧ v =ᵐ[D.μ] g ∧
      ∀ z, ‖harmonicRegCoeff D u z - harmonicRegCoeff D v z‖ < ε := by
  have hp : 0 < ‖u‖ + (‖u‖+1) := by positivity
  obtain ⟨g,hg,v,eq,hv⟩ := harmonic_smooth_dense D u
    (lt_min zero_lt_one (div_pos he hp))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hv
  have hb : ‖v‖ ≤ ‖u‖ + 1 := by linarith [norm_sub_norm_le v u,norm_sub_rev v u]
  exact ⟨v,g,hg,eq,fun z => (harmonic_reg_estimate D u v z).trans_lt
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hb) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ hp).mp h2))⟩

theorem harmonic_reg_formula {u : H} {g : D.G → ℂ} (hu : u =ᵐ[D.μ] g) (z : D.G) :
    harmonicRegCoeff D u z = ∫ x, conj (g x) * g (z⁻¹*x) ∂D.μ := by
  have m := measurePreserving_mul_left D.μ z⁻¹
  rw [harmonicRegCoeff,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu,Lp.coeFn_compMeasurePreserving u m,m.quasiMeasurePreserving.ae hu] with x hx hy hz
  rw [hy,Function.comp_apply,hx,hz,RCLike.inner_apply']

variable [SecondCountableTopology D.G] [SFinite D.μ] [D.μ.IsInvInvariant]

theorem harmonic_reg_pair {f g : D.G → ℂ} (hf : SmoothTest D f) (hg : SmoothTest D g)
    {u : H} (hu : u =ᵐ[D.μ] g) :
    Integrable (fun z => f z * harmonicRegCoeff D u z) D.μ ∧
    (∫ z, f z * harmonicRegCoeff D u z ∂D.μ) =
      ∫ x, conj (g x) * (∫ y, g y * f (x*y⁻¹) ∂D.μ) ∂D.μ := by
  let k := fun z x => f z * (conj (g x) * g (z⁻¹*x))
  have hi : Integrable (Function.uncurry k) (D.μ.prod D.μ) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hf.1.continuous.comp continuous_fst).mul
        ((hg.1.continuous.comp continuous_snd).star.mul
          (hg.1.continuous.comp (continuous_fst.inv.mul continuous_snd)))
    apply HasCompactSupport.intro (hf.2.isCompact.prod hg.2.isCompact)
    rintro ⟨z,x⟩ h
    by_cases hz : z ∈ tsupport f
    · have hx : x ∉ tsupport g := fun hx => h ⟨hz,hx⟩
      simp [Function.uncurry,k,image_eq_zero_of_nmem_tsupport hx]
    simp [Function.uncurry,k,image_eq_zero_of_nmem_tsupport hz]
  have eq (z) : f z * harmonicRegCoeff D u z = ∫ x, k z x ∂D.μ := by
    rw [harmonic_reg_formula D hu,← integral_const_mul]
  simp_rw [eq]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_div_left_eq_self (fun z => k z x) D.μ x,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [k,div_eq_mul_inv,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  ring


variable [LocallyCompactSpace D.G] [TotallyDisconnectedSpace D.G] [D.μ.Regular]

omit [SecondCountableTopology D.G] [SFinite D.μ] [D.μ.IsInvInvariant] in
theorem harmonic_fell_smooth {σ : D.Ω} (ha : harmonicFell D σ)
    (v : D.X σ) (K : Set D.G) (hk : IsCompact K) (ε : ℝ) (he : 0 < ε) :
    ∃ (n : ℕ) (u : Fin n → H),
      (∀ i, ∃ g : D.G → ℂ, SmoothTest D g ∧ u i =ᵐ[D.μ] g) ∧
      ∀ z ∈ K, ‖inner (𝕜:=ℂ) v (D.ρ σ z v) - ∑ j, harmonicRegCoeff D (u j) z‖ ≤ ε := by
  obtain ⟨n,u,hu⟩ := ha v K hk (ε/2) (half_pos he)
  let δ := (ε/2) / (n+1:ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  choose w g hg hw h using fun j => harmonic_reg_smooth D (u j) hδ
  refine ⟨n,w,fun i => ⟨g i,hg i,hw i⟩,?_⟩
  intro z hz
  have hsum : ‖(∑ j, harmonicRegCoeff D (u j) z) - ∑ j, harmonicRegCoeff D (w j) z‖ ≤ ε/2 := by
    rw [← sum_sub_distrib]
    apply le_trans (norm_sum_le _ _)
    refine le_trans (sum_le_sum (fun j _ => (h j z).le)) ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le)
    exact le_of_eq (mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0))
  simpa only [sub_add_sub_cancel] using (norm_add_le _ _).trans ((add_le_add (hu z hz).le hsum).trans_eq (add_halves ε))

omit [SecondCountableTopology D.G] [SFinite D.μ] [D.μ.IsInvInvariant]
  [LocallyCompactSpace D.G] [TotallyDisconnectedSpace D.G] [D.μ.Regular] in
theorem harmonic_form_limit {f a : D.G → ℂ} (hf : SmoothTest D f)
    (hi : Integrable (fun z => f z * a z) D.μ)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ b : D.G → ℂ, Integrable (fun z => f z * b z) D.μ ∧
      0 ≤ (∫ z, f z * b z ∂D.μ).re ∧ ∀ z ∈ tsupport f, ‖a z - b z‖ ≤ ε) :
    0 ≤ (∫ z, f z * a z ∂D.μ).re := by
  let M := ∫ z, ‖f z‖ ∂D.μ
  have hm : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let A := ∫ z, f z * a z ∂D.μ
  change 0 ≤ A.re
  by_contra! hn
  let ε := -A.re / (M+1)
  have he : 0 < ε := div_pos (neg_pos.mpr hn) (by positivity)
  obtain ⟨b,hb,hp',h⟩ := hp ε he
  have hfi := hf.1.continuous.integrable_of_hasCompactSupport (μ:=D.μ) hf.2
  have h1 : ‖(∫ z, f z * b z ∂D.μ) - A‖ ≤ M * ε := by
    unfold A M
    rw [← integral_sub hb hi,← integral_mul_const]
    refine norm_integral_le_of_norm_le (hfi.norm.mul_const ε) (Eventually.of_forall fun z => ?_)
    rw [← mul_sub,norm_mul,norm_sub_rev]
    by_cases hz : z ∈ tsupport f
    · exact mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)
    rw [image_eq_zero_of_nmem_tsupport hz,norm_zero,zero_mul,zero_mul]
  have h2 := (Complex.re_le_norm _).trans h1
  rw [Complex.sub_re] at h2
  have h3 : ε * (M+1) = -A.re := div_mul_cancel₀ _ (by positivity)
  linarith


/-- Pass the regular quadratic form inequality to a weakly contained
representation. There is no spectral measure in this assertion. -/
theorem harmonic_fell_regular {σ : D.Ω} (ha : harmonicFell D σ) :
    harmonicWeakRegular D σ := by
  intro f hf hp v
  have hi := smooth_integrable D hf σ v
  let a := fun z => inner (𝕜:=ℂ) v (D.ρ σ z v)
  have int : Integrable (fun z => f z * a z) D.μ := by
    have e := (innerSL ℂ v).integrable_comp hi
    simpa only [Function.comp_def,innerSL_apply,inner_smul_right,a] using e
  have h := (innerSL ℂ v).integral_comp_comm hi
  simp only [innerSL_apply,inner_smul_right] at h
  rw [← h]
  apply harmonic_form_limit D hf int
  intro ε he
  obtain ⟨n,u,hg,hu⟩ := harmonic_fell_smooth D ha v _ hf.2.isCompact ε he
  have step (i : Fin n) : Integrable (fun z => f z * harmonicRegCoeff D (u i) z) D.μ ∧
      0 ≤ (∫ z, f z * harmonicRegCoeff D (u i) z ∂D.μ).re := by
    obtain ⟨g,sm,eq⟩ := hg i
    obtain ⟨hi',he'⟩ := harmonic_reg_pair D hf sm eq
    refine ⟨hi',?_⟩
    rw [he']
    have sg : SmoothTest D (fun x => conj (g x)) :=
      ⟨sm.1.comp conj,sm.2.comp_left (map_zero _)⟩
    simpa only [starRingEnd_self_apply] using hp _ sg
  refine ⟨fun z => ∑ j, harmonicRegCoeff D (u j) z,?_,?_,hu⟩
  · simp_rw [mul_sum]
    exact integrable_finset_sum _ (fun i _ => (step i).1)
  simp_rw [mul_sum]
  rw [integral_finset_sum _ (fun i _ => (step i).1),Complex.re_sum]
  exact sum_nonneg (fun i _ => (step i).2)

section Local
open scoped Pointwise
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (A : MixedFamily w L)


theorem harmonic_dual_topology :
    SecondCountableTopology L.D.G ∧ TotallyDisconnectedSpace L.D.G := by
  let π := (placeHomeo w L) ∘ projAt w
  have hp : Continuous π := (placeHomeo w L).continuous.comp
    (continuous_quotient_mk' (s:=scalarRel w))
  have ho : IsOpenMap π := (placeHomeo w L).isOpenMap.comp (projective_open w)
  have hs : Function.Surjective π := (placeHomeo w L).surjective.comp Quotient.mk_surjective
  letI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) (fieldAt w)) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → fieldAt w))
  letI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) (fieldAt w)) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → fieldAt w))
  letI : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) (fieldAt w)) :=
    inferInstanceAs (TotallyDisconnectedSpace (Fin 2 → Fin 2 → fieldAt w))
  have hd : Continuous (fun M : Matrix (Fin 2) (Fin 2) (fieldAt w) => M.det) := by
    simp only [Matrix.det_fin_two]
    fun_prop
  letI : LocallyCompactSpace (InvertibleAt w) :=
    (isOpen_ne_fun hd continuous_const).locallyCompactSpace
  letI : SecondCountableTopology (InvertibleAt w) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  refine ⟨(ho.isQuotientMap hp hs).secondCountableTopology ho,?_⟩
  suffices h : TotallySeparatedSpace L.D.G from inferInstance
  apply totallySeparatedSpace_of_t1_of_basis_clopen
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun V hv => hv.2) ?_
  intro x U hx hU
  obtain ⟨y,rfl⟩ := hs x
  obtain ⟨V,hk,hc,hy,hs'⟩ := harmonic_compact_clopen isCompact_singleton
    (hU.preimage hp) (Set.singleton_subset_iff.mpr (show y ∈ π ⁻¹' U from hx))
  exact ⟨π '' V,⟨(hk.image hp).isClosed,ho V hc.2⟩,
    Set.mem_image_of_mem π (Set.singleton_subset_iff.mp hy),Set.image_subset_iff.mpr hs'⟩


include A in
/-- Both Haar measures agree on the compact open subgroup of level zero.
This fixes the scalar between the given measure and its inverse. -/
theorem harmonic_level_inv [SecondCountableTopology L.D.G] : L.D.μ.IsInvInvariant := by
  let K := A.family.levels 0
  have ho : IsOpen (K : Set L.D.G) := A.family.opn 0
  have hk : IsCompact (K : Set L.D.G) := A.family.compact 0
  have hp : L.D.μ (K : Set L.D.G) ≠ 0 := by
    intro h
    have ht : 0 < L.D.μ.real K := A.family.positive 0
    simp [Measure.real,h] at ht
  letI := hk.locallyCompactSpace_of_mem_nhds_of_group (ho.mem_nhds K.one_mem)
  letI := Measure.isHaarMeasure_of_isCompact_nonempty_interior L.D.μ K hk
    ⟨1,mem_interior_iff_mem_nhds.mpr (ho.mem_nhds K.one_mem)⟩ hp hk.measure_lt_top.ne
  have h := Measure.isMulLeftInvariant_eq_smul_of_regular L.D.μ.inv L.D.μ
  have he := congrArg (fun μ : Measure L.D.G => μ (K : Set L.D.G)) h
  have hi : (K : Set L.D.G)⁻¹ = K := by ext x; simp
  simp only [Measure.inv_apply,hi,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul] at he
  have hc : (Measure.haarScalarFactor L.D.μ.inv L.D.μ : ℝ≥0∞) = 1 := by
    apply (ENNReal.mul_left_inj hp hk.measure_lt_top.ne).mp
    rw [one_mul]
    exact he.symm
  constructor
  rw [h,show Measure.haarScalarFactor L.D.μ.inv L.D.μ = 1 from NNReal.eq
    (by exact_mod_cast hc),one_smul]

include A in
theorem harmonic_fell_place {σ : L.D.Ω} (ha : harmonicFell L.D σ) :
    harmonicWeakRegular L.D σ := by
  obtain ⟨hsc,htd⟩ := harmonic_dual_topology w L
  letI := (A.family.compact 0).locallyCompactSpace_of_mem_nhds_of_group
    ((A.family.opn 0).mem_nhds (A.family.levels 0).one_mem)
  letI := harmonic_level_inv w L A
  exact harmonic_fell_regular L.D ha

theorem harmonic_fell_mass
    (hc : BallConductor (F:=F) w τ d) (twist : L.D.Ω → L.D.Ω)
    (r c : ℕ) (Q : JointLabel → Prop) {δ : ℝ} (hδ : δ ≤ 1/2)
    (test : localTestConclusion L.D A.label L.h twist r c Q δ)
    (compat : ∃ σ, harmonicFell L.D σ ∧ Q (twistPair A.label twist σ)) :
    0 < L.pl.real {x | Q (twistPair A.label twist x)} := by
  obtain ⟨σ,ha,hq⟩ := compat
  exact harmonic_compatible_mass w L A hc twist r c Q hδ test
    ⟨σ,harmonic_fell_place w L A ha,hq⟩

end Local
end QuadraticTwists.Hilbert.Hecke
