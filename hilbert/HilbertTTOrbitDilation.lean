import HilbertTTSmoothKirillov

/-! §24, lines 5441–5444. Conjugation transports the spectral measure
of the unipotent action. Clopen masks identify the transported
densities almost everywhere. A translated shell detects the value of
an arbitrary vector at each nonzero frequency. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ComplexConjugate InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "μ₀" => localHaar w.maximalIdeal
variable (D : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
local notation "ν₀" => D.P.ν

theorem tt_clopen_ae (m : Measure K) (f g : K → ℂ)
    (hf : Integrable f m) (hg : Integrable g m)
    (h : ∀ U : Set K, IsClopen U → (∫ x in U, f x ∂m) = ∫ x in U, g x ∂m) :
    f =ᵐ[m] g := by
  let C := {s : Set K | IsClopen s}
  have hb : IsTopologicalBasis C := by
    apply isTopologicalBasis_of_isOpen_of_nhds (fun _ hu => (show IsClopen _ from hu).isOpen)
    intro x U hx hu
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hx)
    exact ⟨Metric.ball x r,⟨IsUltrametricDist.isClosed_ball _ _,Metric.isOpen_ball⟩,
      Metric.mem_ball_self hr,hsub⟩
  have hm : (inferInstance : MeasurableSpace K) = MeasurableSpace.generateFrom C :=
    BorelSpace.measurable_eq.trans hb.borel_eq_generateFrom
  have hp : IsPiSystem C := by
    intro s hs t ht _
    exact (show IsClopen s from hs).inter ht
  refine Integrable.ae_eq_of_forall_setIntegral_eq f g hf hg ?_
  intro s hs ht
  clear ht
  induction s, hs using MeasurableSpace.induction_on_inter hm hp with
  | empty => simp
  | basic s hs => exact h s hs
  | compl s hs ih =>
    have e := h Set.univ isClopen_univ
    rw [setIntegral_univ,setIntegral_univ] at e
    rw [setIntegral_compl hs hf,setIntegral_compl hs hg,e,ih]
  | iUnion s hd hs ih =>
    rw [integral_iUnion hs hd hf.integrableOn,integral_iUnion hs hd hg.integrableOn]
    exact tsum_congr ih

theorem tt_ball_mask (t : K) (U : Set K) (hu : IsClopen U) (hs : U ⊆ Metric.ball t 1) :
    ∃ g : K → ℂ, Continuous g ∧ HasCompactSupport g ∧
      ∀ x, (∫ y, g y * D.ψ (x*y) ∂μ₀) = U.indicator (fun _ => (1:ℂ)) x := by
  let B := (fun x => x+t) ⁻¹' U
  have hb : IsClopen B := hu.preimage (continuous_id.add continuous_const)
  let f := B.indicator (fun _ => (1:ℂ))
  have lc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ B
    · filter_upwards [hb.isOpen.mem_nhds hx] with y hy
      simp [f,hx,hy]
    filter_upwards [hb.isClosed.isOpen_compl.mem_nhds (show x ∈ Bᶜ from hx)] with y hy
    simp [f,hx,show y ∉ B from hy]
  have supp (x) (hx : f x ≠ 0) : ‖x‖ ≤ 1 := by
    have hy : x ∈ B := by by_contra hh; exact hx (Set.indicator_of_not_mem hh _)
    have h' : x+t ∈ Metric.ball t 1 := hs hy
    simpa [Metric.mem_ball,dist_eq_norm] using (Metric.mem_ball.mp h').le
  have hp := place_normalized_character w D (mixed_trace_exact w)
  obtain ⟨g,hg,hk,he⟩ := mask_inversion w hp f lc supp
  refine ⟨fun y => g y * D.ψ (-t*y),
    hg.mul ((conductor_character w hp).1.comp (continuous_const.mul continuous_id)),hk.mul_right,?_⟩
  intro x
  have eq : f (x-t) = U.indicator (fun _ => (1:ℂ)) x := by
    simp [f,B,Set.indicator]
  rw [← eq,← he]
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_assoc,← hp.add,← add_mul,neg_add_eq_sub]

theorem tt_mask_integral (f : K → ℂ) (hf : Integrable f ν₀)
    (g : K → ℂ) (hg : Continuous g) (hc : HasCompactSupport g)
    (U : Set K) (hu : MeasurableSet U)
    (he : ∀ x, (∫ y, g y * D.ψ (x*y) ∂μ₀) = U.indicator (fun _ => (1:ℂ)) x) :
    (∫ x in U, f x ∂ν₀) =
      ∫ y, g y * (∫ x, D.ψ (x*y) * f x ∂ν₀) ∂μ₀ := by
  obtain ⟨hp,hn⟩ := conductor_character w (place_normalized_character w D (mixed_trace_exact w))
  have hi : Integrable (Function.uncurry fun y x => (g y * D.ψ (x*y)) * f x) ((μ₀).prod ν₀) := by
    have hm := (hg.integrable_of_hasCompactSupport (μ:=μ₀) hc).mul_prod hf
    have ht : Continuous (fun p : K × K => D.ψ (p.2*p.1)) :=
      hp.comp (continuous_snd.mul continuous_fst)
    refine hm.mono ?_ (Eventually.of_forall fun p => by
      simp [Function.uncurry,norm_mul,hn])
    have e : (Function.uncurry fun y x => (g y * D.ψ (x*y)) * f x) =
        fun p : K × K => (g p.1 * f p.2) * D.ψ (p.2*p.1) := by
      funext p
      exact mul_right_comm _ _ _
    rw [e]
    exact hm.aestronglyMeasurable.mul ht.aestronglyMeasurable
  have eq (y) : g y * (∫ x, D.ψ (x*y) * f x ∂ν₀) =
      ∫ x, (g y * D.ψ (x*y)) * f x ∂ν₀ := by
    rw [← integral_const_mul]
    simp_rw [mul_assoc]
  simp_rw [eq]
  rw [integral_integral_swap hi,← integral_indicator hu]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_mul_const,he]
  by_cases h : x ∈ U <;> simp [h]

theorem tt_local_fourier_unique (f g : K → ℂ) (hf : Integrable f ν₀) (hg : Integrable g ν₀)
    (h : ∀ y, (∫ x, D.ψ (x*y) * f x ∂ν₀) = ∫ x, D.ψ (x*y) * g x ∂ν₀) :
    f =ᵐ[ν₀] g := by
  let B := fun t : K => Metric.ball t 1
  have ho (t) : IsClopen (B t) := ⟨IsUltrametricDist.isClosed_ball _ _,Metric.isOpen_ball⟩
  have eq (t : K) : ∀ᵐ x ∂ν₀, x ∈ B t → f x = g x := by
    rw [← ae_restrict_iff' (ho t).isOpen.measurableSet]
    refine tt_clopen_ae w _ f g hf.integrableOn hg.integrableOn ?_
    intro U hu
    obtain ⟨b,hb,hc,he⟩ := tt_ball_mask w D t _ (hu.inter (ho t)) Set.inter_subset_right
    have hm := (hu.inter (ho t)).isOpen.measurableSet
    rw [Measure.restrict_restrict hu.isOpen.measurableSet,
      tt_mask_integral w D f hf b hb hc _ hm he,tt_mask_integral w D g hg b hb hc _ hm he]
    simp_rw [h]
  obtain ⟨S,hs,he⟩ := countable_cover_nhds (f:=B) (fun _ => Metric.ball_mem_nhds _ one_pos)
  filter_upwards [(ae_ball_iff hs).mpr (fun t _ => eq t)] with x hx
  obtain ⟨t,ht,hm⟩ := Set.mem_iUnion₂.mp (show x ∈ ⋃ t ∈ S, B t by rw [he]; trivial)
  exact hx t ht hm


variable (i : D.D.Ω)
local notation "r" => D.D.ρ i
local notation "W" => D.P.W i
local notation "h₀" => D.h i
local notation "e" => originalEquiv w D
local notation "a₀" => (fun u : Kˣ => originalEquiv w D (localClass (mellinUnit u)))

theorem tt_spectral_coefficient (v z : D.D.X i) (y : K) :
    (∫ x, D.ψ (x*y) * (conj (W v x) * W z x) ∂ν₀) = ⟪v,r (D.P.N y) z⟫_ℂ := by
  rw [D.P.iso]
  apply integral_congr_ae
  filter_upwards [D.P.action i y z] with x hx
  rw [hx,mul_left_comm]

theorem tt_spectral_conjugate (u : Kˣ) (v z : D.D.X i) (y : K) :
    ⟪r (a₀ u) v,r (D.P.N y) (r (a₀ u) z)⟫_ℂ =
      ⟪v,r (D.P.N (u.val⁻¹*y)) z⟫_ℂ := by
  have h : D.P.N y * a₀ u = a₀ u * D.P.N (u.val⁻¹*y) := by
    rw [← originalEquiv_unipotent,← originalEquiv_unipotent,← map_mul e,← map_mul e]
    have eq := tt_fourier_local u (u.val⁻¹*y)
    rw [mul_inv_cancel_left₀ u.ne_zero] at eq
    rw [eq]
  rw [← D.D.rep,h,D.D.rep]
  exact (LinearMap.norm_map_iff_inner_map_map (𝕜:=ℂ) (r (a₀ u))).mp
    (D.D.norm i (a₀ u)) _ _

theorem tt_spectral_density (u : Kˣ) (v z : D.D.X i) :
    ∀ᵐ x ∂ν₀, conj (W (r (a₀ u) v) x) * W (r (a₀ u) z) x =
      conj (W v (u.val*x)) * W z (u.val*x) := by
  have hm := D.H.inv u.val u.ne_zero
  refine tt_local_fourier_unique w D _ _ (D.P.product i _ _)
    ((hm.integrable_comp (D.P.product i v z).aestronglyMeasurable).mpr (D.P.product i v z)) ?_
  intro y
  rw [tt_spectral_coefficient,tt_spectral_conjugate,← tt_spectral_coefficient]
  rw [← hm.integral_comp (Homeomorph.mulLeft₀ u.val u.ne_zero).measurableEmbedding
    (fun x => D.ψ (x*(u.val⁻¹*y)) * (conj (W v x) * W z x))]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm u.val x,mul_assoc x u.val,mul_inv_cancel_left₀ u.ne_zero]

theorem tt_spectral_shell (t : Kˣ) (x : K) :
    W (r (a₀ t⁻¹) h₀) x = unitIndicator w (x/t.val) := by
  have hs : a₀ t⁻¹ =
      (D.H.e (projAt w (deltaShiftRep w t.val t.ne_zero)))⁻¹ := by
    apply inv_injective
    change (originalEquiv w D (shiftAt w (t⁻¹).val (t⁻¹).ne_zero))⁻¹ = _
    simp only [Units.val_inv_eq_inv_val]
    rw [inv_inv,← map_inv,shift_inv]
    simp only [inv_inv]
    rw [shiftAt]
    change D.H.e ((pglAtHomeo w).symm (pglAtHomeo w _)) = _
    rw [Homeomorph.symm_apply_apply]
  rw [hs]
  exact (D.dilate i t.val t.ne_zero x).trans (congrFun (D.H.vector i) _)

theorem tt_spectral_slice (u t : Kˣ) (z : D.D.X i) :
    ∀ᵐ x ∂ν₀, x/t.val ∈ unitShell w →
      W (r (a₀ u) z) x = W z (u.val*x) := by
  have he : a₀ u * a₀ (u*t)⁻¹ = a₀ t⁻¹ := by
    rw [← map_mul e,← map_mul localClass,← mellinUnit_mul,mul_inv_rev,
      mul_left_comm,mul_inv_cancel,mul_one]
  filter_upwards [tt_spectral_density w D i u (r (a₀ (u*t)⁻¹) h₀) z] with x hx
  intro h
  rw [← D.D.rep,he,tt_spectral_shell,tt_spectral_shell,Units.val_mul,
    mul_div_mul_left _ _ u.ne_zero,unitIndicator,Set.indicator_of_mem h,
    map_one,one_mul,one_mul] at hx
  exact hx

theorem tt_orbit_punctured (u : Kˣ) (z : D.D.X i) :
    ∀ᵐ x ∂ν₀, x ≠ 0 → W (r (a₀ u) z) x = W z (u.val*x) := by
  let V := fun t : Kˣ => {x : K | x / t.val ∈ unitShell w}
  have ho (t) : IsOpen (V t) := (tt_unit_open w).preimage (continuous_id.div_const t.val)
  obtain ⟨S,hs,he⟩ := isOpen_iUnion_countable V ho
  filter_upwards [(ae_ball_iff hs).mpr (fun t _ => tt_spectral_slice w D i u t z)] with x hx
  intro h
  have h' : x ∈ ⋃ t ∈ S, V t := by
    rw [he]
    refine Set.mem_iUnion.mpr ⟨Units.mk0 x h,?_⟩
    change x / x ∈ unitShell w
    rw [div_self h]
    exact norm_one
  obtain ⟨t,ht,hm⟩ := Set.mem_iUnion₂.mp h'
  exact hx t ht hm

theorem tt_orbit_dilation (zero : ν₀ {0} = 0) (u : Kˣ) (z : D.D.X i) :
    ∀ᵐ x ∂ν₀, W (r (a₀ u) z) x = W z (u.val*x) := by
  filter_upwards [tt_orbit_punctured w D i u z,measure_zero_iff_ae_nmem.mp zero]
    with x h hx using h hx


/- A formal trace place need not specify zero mass at the additive
origin. Even if it is an atom, the shell orbit cannot see it. -/
theorem tt_at_atom (atom : ν₀ {0} ≠ 0) {p : K → Prop} (hp : ∀ᵐ x ∂ν₀, p x) : p 0 := by
  obtain ⟨x,hx,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae atom (ae_restrict_of_ae hp)
  rwa [Set.mem_singleton_iff.mp hx] at h

theorem tt_atom_bound (z : D.D.X i) :
    (ν₀).real {0} * ‖W z 0‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  let p := fun x => conj (W z x) * W z x
  have hp : Integrable p ν₀ := D.P.product i z z
  have he (x) : RCLike.re (p x) = ‖W z x‖ ^ 2 := by
    change (p x).re = _
    rw [show p x = W z x * conj (W z x) from mul_comm _ _,Complex.mul_conj,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have h := setIntegral_le_integral (s:={0}) hp.re
    (Eventually.of_forall fun x => (sq_nonneg _).trans_eq (he x).symm)
  rw [integral_singleton,smul_eq_mul,he,integral_re hp] at h
  have eq : (∫ x, p x ∂ν₀) = ⟪z,z⟫_ℂ := (D.P.iso i z z).symm
  rw [eq,inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow,RCLike.ofReal_re] at h
  exact h

theorem tt_atom_riesz (atom : ν₀ {0} ≠ 0) (b : D.D.X i) (hb : W b 0 ≠ 0) :
    ∃ v : D.D.X i, ∀ z, ⟪v,z⟫_ℂ = W z 0 := by
  have hfin : ν₀ {0} < ⊤ :=
    (integrableOn_singleton_iff.mp (D.P.product i b b).integrableOn).resolve_left
      (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hb) hb)
  have hp : 0 < Real.sqrt ((ν₀).real {0}) :=
    Real.sqrt_pos.mpr (ENNReal.toReal_pos atom hfin.ne)
  let p (z : D.D.X i) := fun x => conj (W b x) * W z x
  have hi (y : K) (z : D.D.X i) :
      Integrable (fun x => D.ψ (x*y) * p z x) ν₀ := by
    have h := conductor_character w (place_normalized_character w D (mixed_trace_exact w))
    exact (D.P.product i b z).bdd_mul
      ((h.1.comp (continuous_id.mul continuous_const)).aestronglyMeasurable)
      ⟨1,fun x => (h.2 (x*y)).le⟩
  have he (z : D.D.X i) (f : K → ℂ) (hf : Integrable f ν₀)
      (h : ∀ y, (∫ x, D.ψ (x*y) * f x ∂ν₀) = ⟪b,r (D.P.N y) z⟫_ℂ) : p z 0 = f 0 :=
    tt_at_atom w D atom (tt_local_fourier_unique w D _ _ (D.P.product i b z) hf
      (fun y => (tt_spectral_coefficient w D i b z y).trans (h y).symm))
  let L : D.D.X i →ₗ[ℂ] ℂ :=
    { toFun := fun z => W z 0
      map_add' := by
        intro z a
        apply mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hb)
        rw [mul_add]
        refine he (z+a) (fun x => p z x + p a x)
          ((D.P.product i b z).add (D.P.product i b a)) ?_
        intro y
        simp_rw [mul_add]
        rw [integral_add (hi y z) (hi y a),map_add,inner_add_right]
        exact congrArg₂ (· + ·) (tt_spectral_coefficient w D i b z y)
          (tt_spectral_coefficient w D i b a y)
      map_smul' := fun c z => tt_at_atom w D atom (kirillov_smul w D.D D.ψ D.P i z c) }
  have bound (z) : ‖L z‖ ≤ (Real.sqrt ((ν₀).real {0}))⁻¹ * ‖z‖ := by
    rw [le_inv_mul_iff₀ hp,← sq_le_sq₀ (mul_nonneg hp.le (norm_nonneg _)) (norm_nonneg _),
      mul_pow,Real.sq_sqrt measureReal_nonneg]
    exact tt_atom_bound w D i z
  exact ⟨(InnerProductSpace.toDual ℂ _).symm (L.mkContinuous _ bound),
    fun z => InnerProductSpace.toDual_symm_apply⟩

theorem tt_atom_invariant (atom : ν₀ {0} ≠ 0) (u : Kˣ) (a : K) (z : D.D.X i) :
    ‖W (r (D.P.N a * a₀ u) z) 0‖ = ‖W z 0‖ := by
  have h := tt_at_atom w D atom (tt_spectral_density w D i u z z)
  rw [mul_zero] at h
  have hn := congrArg norm h
  simp only [norm_mul,RCLike.norm_conj] at hn
  rw [D.D.rep,tt_at_atom w D atom (D.P.action i a _),norm_mul,
    (conductor_character w (place_normalized_character w D (mixed_trace_exact w))).2,one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [sq] using hn)

/- Adapt a diagonal subgroup to the lower row of the matrix. -/
theorem tt_adapt_diagonal {k : Type} [Field k] (g : LocalPGL k) :
    ∃ b : k, ∀ u : kˣ, ∃ a : k, ∃ v : kˣ,
      g * localClass (axisUnit (-b)) * localClass (mellinUnit u) * localClass (axisUnit b) =
        localClass (axisUnit a) * localClass (mellinUnit v) * g := by
  obtain ⟨M,rfl⟩ := QuotientGroup.mk'_surjective (localScalars k) g
  change ∃ b : k, ∀ u : kˣ, ∃ a : k, ∃ v : kˣ,
      localClass M * localClass (axisUnit (-b)) * localClass (mellinUnit u) * localClass (axisUnit b) =
        localClass (axisUnit a) * localClass (mellinUnit v) * localClass M
  by_cases h : M.val 1 0 = 0
  · have hd : M.val 1 1 ≠ 0 := by
      intro hz
      exact local_det_ne M (by simp [Matrix.det_fin_two,h,hz])
    refine ⟨0,fun u => ⟨M.val 0 1 * (1-u.val) / M.val 1 1,u,?_⟩⟩
    simp only [← map_mul]
    apply congrArg localClass
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two] <;>
      simp [axisUnit,mellinUnit,detUnit_val,h] <;> (try field_simp) <;> ring
  refine ⟨M.val 1 1 / M.val 1 0,fun u => ⟨M.val 0 0 * (u.val-1) / (u.val * M.val 1 0),u⁻¹,?_⟩⟩
  simp only [← map_mul]
  symm
  refine (local_class_iff _ _).mpr ⟨u,?_⟩
  have hu := u.ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Units.val_mul,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [axisUnit,mellinUnit,detUnit_val,Units.val_inv_eq_inv_val] <;>
    (try field_simp) <;> ring


theorem tt_shell_partition (u : Kˣ) (b : K) :
    ∀ᵐ x ∂ν₀, W (r (a₀ u) (r (D.P.N b) h₀)) x ≠ 0 → ‖u.val*x‖ = 1 := by
  filter_upwards [tt_spectral_density w D i u (r (D.P.N b) h₀) (r (D.P.N b) h₀),
    (D.H.inv u.val u.ne_zero).quasiMeasurePreserving.ae
      (D.P.action i b h₀)] with x hx hy
  intro hn
  by_contra hz
  rw [hy,D.H.vector,unitIndicator,Set.indicator_of_not_mem
    (show u.val*x ∉ unitShell w from hz),mul_zero,mul_zero] at hx
  exact mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hn) hn hx

theorem tt_shell_sequence (g : D.D.G) (b : K) (u : ℕ → Kˣ)
    (hu : Function.Injective (fun n => ‖(u n).val‖)) :
    Orthonormal ℂ (fun n => r g (r (a₀ (u n)) (r (D.P.N b) h₀))) := by
  constructor
  · intro n
    rw [D.D.norm,D.D.norm,D.D.norm,D.H.unit]
  intro n m hnm
  dsimp only
  rw [(LinearMap.norm_map_iff_inner_map_map (𝕜:=ℂ) (r g)).mp (D.D.norm i g),
    D.P.iso]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [tt_shell_partition w D i (u n) b,tt_shell_partition w D i (u m) b] with x hx hy
  by_cases h : W (r (a₀ (u n)) (r (D.P.N b) h₀)) x = 0
  · rw [h,map_zero,zero_mul]; rfl
  have heq := hx h
  rw [norm_mul] at heq
  have hz : ‖x‖ ≠ 0 := right_ne_zero_of_mul (heq.trans_ne one_ne_zero)
  have h' : W (r (a₀ (u m)) (r (D.P.N b) h₀)) x = 0 := by
    by_contra hm
    have heq' := hy hm
    rw [norm_mul] at heq'
    exact hnm (hu (mul_right_cancel₀ hz (heq.trans heq'.symm)))
  rw [h',mul_zero]; rfl

theorem tt_shell_no_atom (atom : ν₀ {0} ≠ 0) (g : D.D.G) :
    W (r g h₀) 0 = 0 := by
  by_contra h
  obtain ⟨z,hz⟩ := tt_atom_riesz w D i atom _ h
  obtain ⟨b,hb⟩ := tt_adapt_diagonal ((originalEquiv w D).symm g)
  obtain ⟨a,ha⟩ := (completionNorm w.maximalIdeal).non_trivial
  let u : ℕ → Kˣ := fun n => (Units.mk0 a (norm_pos_iff.mp (zero_lt_one.trans ha)))^n
  have hu : Function.Injective (fun n => ‖(u n).val‖) := by
    simpa only [u,Units.val_pow_eq_pow_val,Units.val_mk0,norm_pow] using
      (pow_right_strictMono₀ ha).injective
  let v := fun n => r (g * D.P.N (-b)) (r (a₀ (u n)) (r (D.P.N b) h₀))
  have ho : Orthonormal ℂ v := tt_shell_sequence w D i _ b u hu
  have he (n : ℕ) : ‖⟪v n,z⟫_ℂ‖ = ‖W (r g h₀) 0‖ := by
    obtain ⟨c,t,ht⟩ := hb (u n)
    have eq := congrArg e ht
    simp only [map_mul,originalEquiv_unipotent,ContinuousMulEquiv.apply_symm_apply] at eq
    rw [norm_inner_symm,hz]
    unfold v
    rw [← D.D.rep,← D.D.rep,eq,D.D.rep]
    exact tt_atom_invariant w D i atom t c (r g h₀)
  have hs := ho.inner_products_summable z
  simp_rw [he] at hs
  have hzero : ‖W (r g h₀) 0‖ ^ 2 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero
  exact h (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

theorem tt_shell_dilation (u : Kˣ) (g : D.D.G) :
    ∀ᵐ x ∂ν₀, W (r (a₀ u) (r g h₀)) x = W (r g h₀) (u.val*x) := by
  by_cases atom : ν₀ {0} = 0
  · exact tt_orbit_dilation w D i atom u _
  filter_upwards [tt_orbit_punctured w D i u (r g h₀)] with x hx
  by_cases h : x = 0
  · rw [h,mul_zero,← D.D.rep,tt_shell_no_atom w D i atom,tt_shell_no_atom w D i atom]
  exact hx h

theorem tt_shell_canonical (smooth : ∀ᶠ k in 𝓝 (1:D.D.G), r k h₀ = h₀) (g : D.D.G) :
    IsLocallyConstant (fun y : Kˣ => (ttCanonicalPlace w D).P.W i (r g h₀) y.val) ∧
    ∀ u t : Kˣ, (ttCanonicalPlace w D).P.W i (r (a₀ u) (r g h₀)) t.val =
      (ttCanonicalPlace w D).P.W i (r g h₀) (u.val*t.val) :=
  ⟨tt_canonical_lc w D i smooth (tt_shell_dilation w D i) g,
    fun u => tt_canonical_diag w D i smooth (tt_shell_dilation w D i) u g⟩


theorem tt_canonical_family {ι : Type}
    (E : Finset (FinitePlace F))
    (L : ∀ j ∈ E, TracePlace j (mixedTraceChar j) (localExponent (differentIdeal ℤ (𝓞 F)) j))
    {component : ∀ j (hj : j ∈ E), ι → (L j hj).D.Ω} {p : Finset ι}
    (A : TraceLevels E mixedTraceChar L component p) :
    ∀ m ∈ p, ∀ j (hj : j ∈ E), let R := ttCanonicalPlace j (L j hj)
      let σ := component j hj m
      ∀ g : R.D.G, IsLocallyConstant (fun y : (fieldAt j)ˣ =>
        R.P.W σ (R.D.ρ σ g (R.h σ)) y.val) := by
  intro m hm j hj R σ g
  exact (tt_shell_canonical j (L j hj) σ (tt_levels_smooth E L A m hm j hj) g).1


/- Transport the actual level and newvector data. The entries of the
newvector and Fricke tables do not change. Only the almost-everywhere
compatibility proof sees the change of representative. -/
def ttCanonicalLevels {ι : Type} (E : Finset (FinitePlace F))
    (L : ∀ j ∈ E, TracePlace j (mixedTraceChar j) (localExponent (differentIdeal ℤ (𝓞 F)) j))
    {component : ∀ j (hj : j ∈ E), ι → (L j hj).D.Ω} {p : Finset ι}
    (A : TraceLevels E mixedTraceChar L component p) :
    TraceLevels E mixedTraceChar (fun j hj => ttCanonicalPlace j (L j hj)) component p where
  label := A.label
  x := A.x
  R := A.R
  large := A.large
  bound := A.bound
  family := fun v =>
    { table := fun σ =>
        { table := ((A.family v).table σ).table
          residue := ((A.family v).table σ).residue
          translate := ((A.family v).table σ).translate
          fixed := ((A.family v).table σ).fixed }
      span := (A.family v).span
      compatible := by
        intro σ _T z
        let D := L v.val v.property
        let s := ((A.family v).table σ).table.embed z
        filter_upwards [(A.family v).compatible σ z,tt_canonical_ae v.val D (D.P.W σ s)]
          with y hy he
        intro h
        obtain ⟨m,hm⟩ := hy h
        exact ⟨m,he.trans hm⟩
      fricke := fun σ =>
        { a := ((A.family v).fricke σ).a
          ne := ((A.family v).fricke σ).ne
          norm := ((A.family v).fricke σ).norm
          sign := ((A.family v).fricke σ).sign
          shifts := ((A.family v).fricke σ).shifts
          eigen := ((A.family v).fricke σ).eigen }
      a := (A.family v).a
      ne := (A.family v).ne
      common := (A.family v).common
      levels := (A.family v).levels
      member := (A.family v).member
      opn := (A.family v).opn
      compact := (A.family v).compact
      positive := (A.family v).positive
      finite := (A.family v).finite
      dim := (A.family v).dim
      satake := (A.family v).satake
      special := (A.family v).special }

end QuadraticTwists.Hilbert.Hecke
