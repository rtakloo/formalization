import HilbertTTGoodRealization
import HilbertKirillovAverages
import HilbertTTWhittakerFourier

/-! §24, v1 lines 5441–5444. Exceptional-place realization on the actual
packet. A small Fourier mask compares any algebraic Whittaker functional
on the cyclic span with the Kirillov value at the inverse different.
Only the restriction to a finite-dimensional orbit span is integrated. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
open scoped InnerProductSpace

theorem tt_finite_orbit_integral {B X : Type} [TopologicalSpace B] [MeasurableSpace B]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (μ : Measure B) (d : X →ₗ[ℂ] ℂ) (f : B → X) (hf : IsLocallyConstant f)
    (g : B → ℂ) (hc : HasCompactSupport g) (hi : Integrable (fun y => g y • f y) μ) :
    d (∫ y, g y • f y ∂μ) = ∫ y, g y * d (f y) ∂μ := by
  let T := tsupport g
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hc
  let U := Submodule.span ℂ (Set.range (fun y : T => f y.val))
  letI : FiniteDimensional ℂ U :=
    FiniteDimensional.span_of_finite ℂ (hf.comp_continuous continuous_subtype_val).range_finite
  let l := d.comp U.subtype
  obtain ⟨e,he,_⟩ := exists_extension_norm_eq U (⟨l,l.continuous_of_finiteDimensional⟩ : U →L[ℂ] ℂ)
  have hm (y) : g y • f y ∈ U := by
    by_cases h : y ∈ T
    · exact U.smul_mem _ (Submodule.subset_span ⟨⟨y,h⟩,rfl⟩)
    rw [show g y = 0 from not_ne_iff.mp (fun h0 => h (subset_tsupport g h0)),zero_smul]
    exact U.zero_mem
  have hu : (∫ y, g y • f y ∂μ) ∈ U := by
    let k : B → U := fun y => ⟨_,hm y⟩
    have ee : (∫ y, g y • f y ∂μ) = U.subtypeₗᵢ (∫ y, k y ∂μ) :=
      U.subtypeₗᵢ.integral_comp_comm (μ:=μ) k
    rw [ee]
    exact (∫ y, k y ∂μ).property
  have eq (x : X) (hx : x ∈ U) : e x = d x := he ⟨x,hx⟩
  rw [← eq _ hu,← e.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with y
  rw [eq _ (hm y),map_smul,smul_eq_mul]

section Local
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "G" => LocalPGL K
local notation "μ" => localHaar w.maximalIdeal
variable (D : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (i : D.D.Ω)
local notation "r" => D.D.ρ i
local notation "h" => D.h i
local notation "W" => D.P.W i
local notation "e" => originalEquiv w D

theorem tt_mask_zero (s : Set K) (hs : s ∈ 𝓝 (0:K)) :
    ∃ (f g : K → ℂ), f (0:K) = 1 ∧ (∀ x ∉ s, f x = 0) ∧
      Continuous g ∧ HasCompactSupport g ∧
      ∀ x, (∫ y, g y * D.ψ (x*y) ∂μ) = f x := by
  have ht : Metric.closedBall (0:K) 1 ∈ 𝓝 (0:K) :=
    Metric.closedBall_mem_nhds _ one_pos
  obtain ⟨a,ha,hs'⟩ := Metric.mem_nhds_iff.mp (inter_mem hs ht)
  let B := Metric.ball (0:K) a
  have hb : IsClopen B := ⟨IsUltrametricDist.isClosed_ball _ _,Metric.isOpen_ball⟩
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
    simpa only [Metric.mem_closedBall,dist_zero_right] using (hs' hy).2
  obtain ⟨g,hg,hc,eq⟩ := mask_inversion w (place_normalized_character w D (mixed_trace_exact w)) f lc supp
  exact ⟨f,g,Set.indicator_of_mem (Metric.mem_ball_self ha) _,
    fun x hx => Set.indicator_of_not_mem (fun hy => hx (hs' hy).1) _,hg,hc,eq⟩

theorem tt_mask_near (t : K) (s : Set K) (hs : s ∈ 𝓝 t) :
    ∃ (f g : K → ℂ), f t = 1 ∧ (∀ x ∉ s, f x = 0) ∧
      Continuous g ∧ HasCompactSupport g ∧
      ∀ x, (∫ y, g y * D.ψ (x*y) ∂μ) = f x := by
  have ht : Tendsto (fun y => y+t) (𝓝 (0:K)) (𝓝 t) := by
    simpa using ((continuous_id.add continuous_const : Continuous (fun y : K => y+t)).tendsto 0)
  obtain ⟨f,g,hf,hz,hg,hk,he⟩ := tt_mask_zero w D _ (ht hs)
  have hp := place_normalized_character w D (mixed_trace_exact w)
  refine ⟨fun x => f (x-t),fun y => g y * D.ψ (-t*y),by simpa using hf,?_,
    hg.mul ((conductor_character w hp).1.comp (continuous_const.mul continuous_id)),
    hk.mul_right,?_⟩
  · intro x hx
    apply hz
    simpa only [Set.mem_preimage,sub_add_cancel] using hx
  intro x
  dsimp only
  rw [← he]
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_assoc,← hp.add,← add_mul,neg_add_eq_sub]

theorem tt_shell_orbit_lc (smooth : ∀ᶠ k in 𝓝 (1:D.D.G), r k h = h) (a : D.D.G) :
    IsLocallyConstant (fun y => r (D.P.N y) (r a h)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have ht : Tendsto (fun y => y-x) (𝓝 x) (𝓝 (0:K)) := by
    simpa using ((continuous_id.sub continuous_const : Continuous (fun y : K => y-x)).tendsto x)
  filter_upwards [ht.eventually (tt_smooth_translate w D i a smooth)] with y hy
  calc
    _ = r (D.P.N x) (r (D.P.N (y-x)) (r a h)) := by
      rw [← D.D.rep i (D.P.N x),← place_unip_add,add_sub_cancel]
    _ = _ := by rw [hy]

theorem tt_mask_functional (smooth : ∀ᶠ k in 𝓝 (1:D.D.G), r k h = h)
    (t : K) (l : D.D.X i →ₗ[ℂ] ℂ)
    (hl : ∀ b a, l (r (D.P.N b) (r a h)) = D.ψ (t*b) * l (r a h))
    (a b : D.D.G) (c : ℂ)
    (hc : ∀ᶠ x in 𝓝 t, W (r a h) x = c * W (r b h) x) :
    l (r a h) = c * l (r b h) := by
  obtain ⟨f,g,hf,hs,hg,hk,he⟩ := tt_mask_near w D t {x | W (r a h) x = c * W (r b h) x} hc
  let U := unipotentAverage w D.D D.ψ D.P g hg hk i
  have eval (t : D.D.G) : l (U (r t h)) = l (r t h) := by
    change l (∫ y, g y • r (D.P.N y) (r t h) ∂μ) = _
    rw [tt_finite_orbit_integral μ l _ (tt_shell_orbit_lc w D i smooth t) g hk
      (unipotent_integrable w D.D D.ψ D.P g hg hk i _)]
    simp_rw [hl,← mul_assoc]
    rw [integral_mul_const,he,hf,one_mul]
  have eq : U (r a h) = c • U (r b h) := by
    apply ext_inner_left ℂ
    intro x
    have e' := unipotent_coefficient w D.D D.ψ D.P g hg hk
      (place_normalized_character w D (mixed_trace_exact w)) f he i x
    unfold U
    rw [inner_smul_right,e',e',← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : W (r a h) y = c * W (r b h) y
    · rw [hy]; ring
    · rw [hs y hy,zero_mul,zero_mul,mul_zero]
  rw [← eval a,eq,map_smul,smul_eq_mul,eval]

local notation "a₀" => (fun y : Kˣ => localClass (mellinUnit y))

theorem tt_exceptional_reference (t : Kˣ) :
    W (r (e (a₀ t⁻¹)) h) t.val = 1 := by
  have hs : e (a₀ t⁻¹) =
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
  have dil : W (r (D.H.e (projAt w (deltaShiftRep w t.val t.ne_zero)))⁻¹ h) t.val =
      W h (t.val/t.val) := D.dilate i t.val t.ne_zero t.val
  rw [dil,div_self t.ne_zero,D.H.vector,unitIndicator,
    Set.indicator_of_mem (show (1:K) ∈ unitShell w from norm_one)]

theorem tt_exceptional_formula
    (smooth : ∀ᶠ k in 𝓝 (1:D.D.G), r k h = h)
    (lc : ∀ g : D.D.G, IsLocallyConstant (fun y : Kˣ => W (r g h) y.val))
    (t : Kˣ) (l : D.D.X i →ₗ[ℂ] ℂ)
    (hl : ∀ b g, l (r (D.P.N b) (r g h)) = D.ψ (t.val*b) * l (r g h)) (g : D.D.G) :
    l (r g h) = W (r g h) t.val * l (r (e (a₀ t⁻¹)) h) := by
  apply tt_mask_functional w D i smooth t.val l hl
  rw [← (IsOpenUnits.isOpenEmbedding_unitsVal (M:=K)).map_nhds_eq t,Filter.eventually_map]
  filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (lc g) t,
    (IsLocallyConstant.iff_eventually_eq _).mp (lc (e (a₀ t⁻¹))) t] with y hy hz
  rw [hy,hz,tt_exceptional_reference,mul_one]

theorem tt_exceptional_diagonal
    (smooth : ∀ᶠ k in 𝓝 (1:D.D.G), r k h = h)
    (lc : ∀ g : D.D.G, IsLocallyConstant (fun y : Kˣ => W (r g h) y.val))
    (t : Kˣ) (l : D.D.X i →ₗ[ℂ] ℂ)
    (hl : ∀ b g, l (r (D.P.N b) (r g h)) = D.ψ (t.val*b) * l (r g h))
    (y : Kˣ) (g : D.D.G) :
    l (r (e (a₀ y) * g) h) = W (r g h) (t.val*y.val) * l (r (e (a₀ t⁻¹)) h) := by
  let f := l.comp (r (e (a₀ y))).toLinearEquiv.toLinearMap
  have hf (b : K) (z : D.D.G) :
      f (r (D.P.N b) (r z h)) = D.ψ ((t*y).val*b) * f (r z h) := by
    have he : e (a₀ y) * D.P.N b = D.P.N (y.val*b) * e (a₀ y) := by
      rw [← originalEquiv_unipotent,← originalEquiv_unipotent,← map_mul e,← map_mul e,
        tt_fourier_local]
    change l (r (e (a₀ y)) (r (D.P.N b) (r z h))) = _ * l (r (e (a₀ y)) (r z h))
    rw [← D.D.rep,he,D.D.rep,← D.D.rep i (e (a₀ y)),hl,Units.val_mul,mul_assoc]
  have eq := tt_exceptional_formula w D i smooth lc (t*y) f hf g
  change l (r (e (a₀ y)) (r g h)) =
    W (r g h) (t.val*y.val) * l (r (e (a₀ y)) (r (e (a₀ (t*y)⁻¹)) h)) at eq
  rw [← D.D.rep,← D.D.rep,← map_mul e,← map_mul localClass,← mellinUnit_mul,
    mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul] at eq
  exact eq

variable [Countable F] [IsTotallyReal F]
    (η : InfinitePlace F → Measure RealPGL) [∀ v, (η v).IsHaarMeasure]
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "act" => continuousRight m η
local notation "N" => (fun t : K => localClass (axisUnit t))
local notation "I₀" => (fun g : G => ((ttFiniteInsert w g,1) : TraceGroup F))
local notation "Z₀" => (Submodule.span ℂ (Set.range (fun g : G => D.D.ρ i (originalEquiv w D g) (D.h i))))

/- The analytic input is just local constancy on nonzero arguments of
the chosen Kirillov representatives of the shell orbit. No pointwise
linearity, torus covariance or uniqueness of these representatives
is needed. -/
theorem tt_exceptional_cyclic
    (smooth : ∀ᶠ k in 𝓝 (1:D.D.G), r k h = h)
    (lc : ∀ g : D.D.G, IsLocallyConstant (fun y : Kˣ => W (r g h) y.val))
    (T : D.D.X i →ₗ[ℂ] Lp ℂ 2 Ω)
    (inter : ∀ g z, T (r (e g) z) = traceRight m η (I₀ g) (T z))
    (u : C) (hu : T h = u.val) (d : C →ₗ[ℂ] ℂ)
    (hd : ∀ b z, d (act (I₀ (N b)) z) = mixedTraceChar w b * d z)
    (hn : ∃ g, d (act (I₀ g) u) ≠ 0) :
    ∃ B : G → ℂ, TTPlaceRealization η I₀ N (mixedTraceChar w) u.val B ∧
      ∀ y : Kˣ, ∀ g, B (a₀ y * g) = whittakerAt w D i (r (e g) h) y.val := by
  have hs (g : G) : r (e g) h ∈ Z₀ := Submodule.subset_span ⟨g,rfl⟩
  let o : G → Z₀ := fun g => ⟨_,hs g⟩
  have hspan : Z₀ ≤ Submodule.comap T C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change T (r (e g) h) ∈ C
    rw [inter,hu]
    exact continuousRight_mem m η _ u
  let j : Z₀ →ₗ[ℂ] C := (T.comp (Z₀).subtype).codRestrict C (fun z => hspan z.property)
  have ho (g : G) : j (o g) = act (I₀ g) u := by
    apply Subtype.ext
    change T (r (e g) h) = traceRight m η (I₀ g) u.val
    rw [inter,hu]
  have hstable (g : G) : Z₀ ≤ Submodule.comap (r (e g)).toLinearEquiv.toLinearMap Z₀ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change r (e g) (r (e b) h) ∈ Z₀
    rw [← D.D.rep,← map_mul]
    exact hs _
  let R (g : G) : Module.End ℂ Z₀ :=
    ((r (e g)).toLinearEquiv.toLinearMap.comp (Z₀).subtype).codRestrict Z₀
      (fun z => hstable g z.property)
  let ρ : G →* Module.End ℂ Z₀ :=
    { toFun := R
      map_one' := by
        ext z
        change r (e 1) z.val = z.val
        rw [map_one,packetBad_one]
      map_mul' := by
        intro g b
        refine LinearMap.ext fun z => Subtype.ext ?_
        change r (e (g*b)) z.val = r (e g) (r (e b) z.val)
        rw [map_mul,D.D.rep] }
  have hj (g : G) (z : Z₀) : j (ρ g z) = act (I₀ g) (j z) := Subtype.ext (inter g z.val)
  have hr (g b : G) : ρ g (o b) = o (g*b) := by
    apply Subtype.ext
    change r (e g) (r (e b) h) = r (e (g*b)) h
    rw [map_mul,D.D.rep]
  let t : Kˣ := Units.mk0 D.Δ⁻¹ (inv_ne_zero (delta_ne w (placeModel w D)))
  let v := o (a₀ t⁻¹)
  have form (l : Z₀ →ₗ[ℂ] ℂ)
      (hl : ∀ b z, l (ρ (N b) z) = mixedTraceChar w b * l z)
      (y : Kˣ) (g : G) :
      l (o (a₀ y * g)) = whittakerAt w D i (r (e g) h) y.val * l v := by
    obtain ⟨f,hf⟩ := l.exists_extend
    have he (b : K) (z : D.D.G) :
        f (r (D.P.N b) (r z h)) = D.ψ (t.val*b) * f (r z h) := by
      obtain ⟨z,rfl⟩ := (originalEquiv w D).surjective z
      have eq := hl b (o z)
      rw [← hf] at eq
      change f (r (e (N b)) (r (e z) h)) = mixedTraceChar w b * f (r (e z) h) at eq
      have hc : D.ψ (t.val*b) = mixedTraceChar w b := by
        change D.ψ (D.Δ⁻¹*b) = _
        rw [D.hψ,mul_inv_cancel_left₀ (show D.Δ ≠ 0 from delta_ne w (placeModel w D))]
      rw [hc,← originalEquiv_unipotent]
      exact eq
    rw [← hf]
    change f (r (e (a₀ y * g)) h) = W (r (e g) h) (t.val*y.val) * f (r (e (a₀ t⁻¹)) h)
    rw [map_mul e]
    exact tt_exceptional_diagonal w D i smooth lc t f he y (e g)
  let l := d.comp j
  have hl (b : K) (z : Z₀) : l (ρ (N b) z) = mixedTraceChar w b * l z := by
    rw [LinearMap.comp_apply,hj,hd]; rfl
  have hv : l v ≠ 0 := by
    obtain ⟨g,hg⟩ := hn
    have eq := form l hl 1 g
    simp only [mixed_mellin_one,map_one,one_mul] at eq
    intro hz
    rw [hz,mul_zero,LinearMap.comp_apply,ho] at eq
    exact hg eq
  let ℓ := (l v)⁻¹ • l
  have hℓ (b : K) (z : Z₀) : ℓ (ρ (N b) z) = mixedTraceChar w b * ℓ z := by
    simp only [ℓ,LinearMap.smul_apply,smul_eq_mul,hl]
    ring
  have unit : ℓ v = 1 := inv_mul_cancel₀ hv
  refine ⟨fun g => ℓ (o g),⟨Z₀,inferInstance,inferInstance,ρ,o 1,ℓ,j,?_,hj,?_,hℓ,.inl ?_⟩,?_⟩
  · change T (r (e 1) h) = u.val
    rw [map_one,packetBad_one,hu]
  · intro g; rw [hr,mul_one]
  · intro f hf
    refine ⟨f v,?_⟩
    obtain ⟨p,hp⟩ := f.exists_extend
    obtain ⟨q,hq⟩ := (f v • ℓ).exists_extend
    have eq (g : G) : f (o g) = (f v • ℓ) (o g) := by
      have ea := form f hf 1 g
      have eb := form ℓ hℓ 1 g
      simp only [mixed_mellin_one,map_one,one_mul] at ea eb
      rw [LinearMap.smul_apply,smul_eq_mul,eb,unit,mul_one,mul_comm,ea]
    refine LinearMap.ext fun z => ?_
    rw [← hq,← hp]
    refine LinearMap.eqOn_span (R:=ℂ) (f:=p) (g:=q) ?_ z.property
    rintro _ ⟨g,rfl⟩
    exact (LinearMap.congr_fun hp (o g)).trans ((eq g).trans (LinearMap.congr_fun hq (o g)).symm)
  · intro y g
    exact (form ℓ hℓ y g).trans (by rw [unit,mul_one])
end Local
variable {F : Type} [Field F] [NumberField F] [Countable F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "m" => finitePGLHaar F
variable (η : InfinitePlace F → Measure RealPGL) [∀ v, (η v).IsHaarMeasure]
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "H" => Lp ℂ 2 Ω
variable (E : Finset (FinitePlace F))
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (v : InfinitePlace F) (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (vol : (ξ.restrict s).real Set.univ = 1)
attribute [local instance] projMeas projBorel
variable {ι : Type} {k : ℝ}
    {component : ∀ w (hw : w ∈ E), (ι → (L w hw).D.Ω)}
    {p : Finset ι} {n : InfinitePlace F → ℕ}
    (α : ι → FinitePlace F → ℂˣ)
variable (M : PacketModel E mixedTraceChar L component p (fun _ => 0)
    (fun i (a : Places (mixedPrimeSet E) k) => 2 * (α i (goodPlace a) : ℂ).re)
    η n (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (regular : M.ρ = traceRight (finitePGLHaar F) η) (i : p)
local notation "u₀" => (fun b : E => TracePlace.h (L (Subtype.val b) (Subtype.property b)) (component (Subtype.val b) (Subtype.property b) (Subtype.val i)))
include cover v axis vol regular in
theorem tt_finite_packet (powers : M.AllPowers)
    (A₀ : TraceLevels E mixedTraceChar L component p)
    {cusp : Submodule ℂ H} (inc : cusp ≤ harmonicCuspSpace m η ξ s)
    (low : ∀ j z, M.fixedVector A₀ j z ∈ cusp)
    (ha : ∀ w ∉ E, ‖(α i.val w:ℂ)‖ = 1) :
    let vec := M.shellIn A₀ regular (fun w => (mixed_prime_mem E w).mpr) low i.val
    vec.val ∈ C →
    (∀ w : P, w ∉ E → k < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) →
      (∫ y in sphericalSet w 1,
        traceRight m η (ttFiniteInsert w (pglAtHomeo w y),1) vec.val ∂sphericalHaar w) =
      ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) *
        ((2*(α i.val w:ℂ).re:ℝ):ℂ)) • vec.val) →
    (∀ w (hw : w ∈ E), let D := L w hw
      let σ := component w hw i.val
      ∀ g : D.D.G, IsLocallyConstant (fun y : (fieldAt w)ˣ =>
        D.P.W σ (D.D.ρ σ g (D.h σ)) y.val)) →
    ∃ B : ∀ w : P, LocalPGL (fieldAt w) → ℂ,
      (∀ w : P, TTPlaceRealization η (fun g => (ttFiniteInsert w g,1))
        (fun b => localClass (axisUnit b)) (mixedTraceChar w) vec.val (B w)) ∧
      (∀ w (hw : w ∈ E) (y : (fieldAt w)ˣ) g,
        B w (localClass (mellinUnit y) * g) = whittakerAt w (L w hw) (component w hw i.val)
          ((L w hw).D.ρ (component w hw i.val) (originalEquiv w (L w hw) g)
            ((L w hw).h (component w hw i.val))) y.val) ∧
      (∀ w ∉ E, MixedSphericalTable w (B w) (α i.val w)) := by
  intro vec smooth tail lc
  have good := tt_good_packet η E L cover v ξ s axis vol α M regular i powers A₀ inc low ha smooth tail
  let u : C := ⟨vec.val,smooth⟩
  have hc : u.val ∈ harmonicCuspSpace m η ξ s := inc vec.property.1
  have hn : u.val ≠ 0 := by
    have hu : ⟪u.val,u.val⟫_ℂ = 1 := packetShell_unit M A₀ regular
      (fun w => (mixed_prime_mem E w).mpr) low i.val i.property
    intro hz
    rw [hz,inner_zero_left] at hu
    exact zero_ne_one hu
  have bad (w : P) (hw : w ∈ E) : ∃ B : LocalPGL (fieldAt w) → ℂ,
      TTPlaceRealization η (fun g => (ttFiniteInsert w g,1))
        (fun b => localClass (axisUnit b)) (mixedTraceChar w) vec.val B ∧
      ∀ (y : (fieldAt w)ˣ) g,
        B (localClass (mellinUnit y) * g) = whittakerAt w (L w hw) (component w hw i.val)
          ((L w hw).D.ρ (component w hw i.val) (originalEquiv w (L w hw) g)
            ((L w hw).h (component w hw i.val))) y.val := by
    let j : E := ⟨w,hw⟩
    let T := (pairMultilinear (M.vector i) (M.vector_pair i)).toLinearMap u₀ j
    have inter (g : LocalPGL (fieldAt w)) (z) :
        T ((L w hw).D.ρ (component w hw i.val) (originalEquiv w (L w hw) g) z) =
          traceRight m η (ttFiniteInsert w g,1) (T z) :=
      (harmonic_packet_insert M regular (fun q => (mixed_prime_mem E q).mpr) i j u₀ z g).symm
    have hu : T ((L w hw).h (component w hw i.val)) = u.val := by
      change M.vector i (Function.update u₀ j (u₀ j)) = vec.val
      rw [Function.update_eq_self]
      exact (M.shellIn_val A₀ regular (fun q => (mixed_prime_mem E q).mpr) low i.val i.property).symm
    obtain ⟨d,hd,hg⟩ := tt_cusp_slice η E L cover v ξ s axis vol w u hn hc
    exact tt_exceptional_cyclic w (L w hw) (component w hw i.val) η
      (tt_levels_smooth E L A₀ i.val i.property w hw) (lc w hw) T inter u hu d hd hg
  choose B hB using bad
  choose Y hY using good
  refine ⟨fun w => if hw : w ∈ E then B w hw else Y w hw,?_,?_,?_⟩
  · intro w
    by_cases hw : w ∈ E
    · simp only [dif_pos hw]; exact (hB w hw).1
    · simp only [dif_neg hw]; exact (hY w hw).1
  · intro w hw
    simp only [dif_pos hw]
    exact (hB w hw).2
  · intro w hw
    simp only [dif_neg hw]
    exact (hY w hw).2

end QuadraticTwists.Hilbert.Hecke
