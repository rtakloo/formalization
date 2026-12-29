import HilbertHarmonicPacketShell
import HilbertTTSphericalTable
import HilbertWhittakerInsertion

/-! §24, v1 lines 5439–5440. Construct the one-place model of the
spherical member of a packet from its actual translates. A nonzero
cuspidal vector has a nonzero Whittaker coefficient at some translate.
The degree-one Hecke law controls every equivariant functional on the
cyclic space, so local irreducibility is not needed here. -/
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
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [Countable F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "m" => finitePGLHaar F
local notation "τ" => mixedTraceChar (F:=F)
local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar
variable (η : InfinitePlace F → Measure RealPGL) [∀ v, (η v).IsHaarMeasure]
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "act" => continuousRight m η
local notation "ev" => evaluation C (continuousClasses_reps Ω)
local notation "H" => Lp ℂ 2 Ω
variable (E : Finset (FinitePlace F))
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (v : InfinitePlace F) (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (vol : (ξ.restrict s).real Set.univ = 1)
local notation "J" => whittakerLinear v E τ L mixed_trace_exact (mixed_different_support E cover)
  ψ mixed_trace_diagonal (fun _ => rfl) ξ s axis vol Ω

include L cover v axis vol in
theorem tt_cusp_nonzero_translate (u : C) (hu : u.val ≠ 0)
    (hc : u.val ∈ harmonicCuspSpace m η ξ s) :
    ∃ g : TraceGroup F, J (act g u) ≠ 0 := by
  by_contra! h
  let φ := fun y => ev y u
  have cont : Continuous φ := evaluation_cont C (continuousClasses_reps Ω) u
  have ae : ⇑u.val =ᵐ[Ω] φ := evaluation_ae C (continuousClasses_reps Ω) u
  have c := tt_cusp_closed_pointwise ξ axis vol m η u.val hc φ cont ae axis
  have hz (g : TraceGroup F) : whittakerAxis ψ ξ s φ g = 0 :=
    (whittakerLinear_right m η v E τ L mixed_trace_exact (mixed_different_support E cover)
      ψ mixed_trace_diagonal (fun _ => rfl) ξ s axis vol g u).symm.trans (h g)
  have zeroφ (y : TraceQuotient F) : φ y = 0 := by
    obtain ⟨g,rfl⟩ := leftProjection_surj (diagonalPGL F).range y
    rw [tt_fourier_at ξ s axis φ vol cont g (c g) (by simp only [hz]; exact summable_zero)]
    simp only [hz,tsum_zero]
  apply hu
  apply Lp.ext
  refine ae.trans (EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 Ω).symm)
  exact Eventually.of_forall zeroφ

variable (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "G" => LocalPGL K
local notation "N" => (fun t : K => localClass (axisUnit t))
local notation "I₀" => (fun g : G => ((ttFiniteInsert w g,1) : TraceGroup F))

include L cover v axis vol in
theorem tt_cusp_slice (u : C) (hu : u.val ≠ 0)
    (hc : u.val ∈ harmonicCuspSpace m η ξ s) :
    ∃ d : C →ₗ[ℂ] ℂ, (∀ t z, d (act (I₀ (N t)) z) = τ w t * d z) ∧
      ∃ g : G, d (act (I₀ g) u) ≠ 0 := by
  obtain ⟨g,hg⟩ := tt_cusp_nonzero_translate η E L cover v ξ s axis vol u hu hc
  let y := g.1 w
  let a := g * (I₀ y)⁻¹
  have ha : a.1 w = 1 := by
    change g.1 w * (ttFiniteInsert w y w)⁻¹ = 1
    rw [tt_finsert_same,mul_inv_cancel]
  have comm (z : G) : a * I₀ z = I₀ z * a := by
    refine Prod.ext (Subtype.ext (funext fun j => ?_)) ((mul_one a.2).trans (one_mul _).symm)
    change a.1 j * ttFiniteInsert w z j = ttFiniteInsert w z j * a.1 j
    by_cases h : j = w
    · subst j; rw [ha,one_mul,mul_one]
    rw [tt_finsert_other _ _ h,one_mul,mul_one]
  refine ⟨(J).comp (act a),?_,y,?_⟩
  · intro t z
    simp only [LinearMap.comp_apply]
    rw [← continuousRight_mul,comm]
    dsimp only
    rw [tt_finsert_axis,continuousRight_mul,
      whittakerLinear_unipotent,finitePlace_character ψ τ mixed_trace_exact (fun _ => rfl)]
  rw [LinearMap.comp_apply,← continuousRight_mul,show a * I₀ y = g from inv_mul_cancel_right _ _]
  exact hg


section Cyclic
variable (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1)
    (B : GoodVector w (2*(α:ℂ).re) 1)
    (hc : BallConductor (F:=F) w (mixedTraceChar w) 0)
local notation "Z₀" => (Submodule.span ℂ (Set.range (fun g => B.ρ g B.v)))

/- On the cyclic smooth space evaluation at the spherical vector
is injective on equivariant forms, by the Hecke recurrence. -/
omit [Countable F] [IsTotallyReal F] in
include ha hc in
theorem tt_good_unique (d : Z₀ →ₗ[ℂ] ℂ)
    (o : G → Z₀) (ho : ∀ g, (o g).val = B.ρ g B.v)
    (he : ∀ t g, d (o (N t*g)) = τ w t * d (o g))
    (hz : d (o 1) = 0) : d = 0 := by
  have hs (g : G) : B.ρ g B.v ∈ Z₀ := Submodule.subset_span ⟨g,rfl⟩
  have eq (g : G) : (⟨B.ρ g B.v,hs g⟩ : Z₀) = o g := Subtype.ext (ho g).symm
  have h (g : G) : d (o g) = 0 := by
    by_contra hne
    have e := tt_spherical_smooth w B (τ w) hc Z₀ hs d
      (by intro t x; rw [eq,eq,he]) ⟨g,by rwa [eq]⟩ α rfl ha
    exact e.1 ((congrArg d (eq 1)).trans hz)
  obtain ⟨f,hf⟩ := d.exists_extend
  ext z
  change d z = 0
  rw [← hf,LinearMap.comp_apply]
  refine LinearMap.eqOn_span (R:=ℂ) (f:=f) (g:=0) ?_ z.property
  rintro _ ⟨g,rfl⟩
  have h' := (LinearMap.congr_fun hf (o g)).trans (h g)
  simpa only [LinearMap.comp_apply,Submodule.subtype_apply,ho,LinearMap.zero_apply] using h'

include ha hc in
theorem tt_good_cyclic (T : B.X →ₗ[ℂ] H)
    (inter : ∀ g z, T (B.ρ g z) = traceRight m η (I₀ g) (T z))
    (u : C) (hu : T B.v = u.val) (d : C →ₗ[ℂ] ℂ)
    (hd : ∀ t z, d (act (I₀ (N t)) z) = τ w t * d z)
    (hn : ∃ g, d (act (I₀ g) u) ≠ 0) :
    ∃ W : G → ℂ, TTPlaceRealization η I₀ N (τ w) u.val W ∧
      MixedSphericalTable w W α := by
  have hs (g : G) : B.ρ g B.v ∈ Z₀ := Submodule.subset_span ⟨g,rfl⟩
  let o : G → Z₀ := fun g => ⟨B.ρ g B.v,hs g⟩
  have hspan : Z₀ ≤ Submodule.comap T C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change T (B.ρ g B.v) ∈ C
    rw [inter,hu]
    exact continuousRight_mem m η _ u
  let j : Z₀ →ₗ[ℂ] C := (T.comp (Z₀).subtype).codRestrict C (fun z => hspan z.property)
  have ho (g : G) : j (o g) = act (I₀ g) u := by
    apply Subtype.ext
    change T (B.ρ g B.v) = traceRight m η (I₀ g) u.val
    rw [inter,hu]
  have hstable (g : G) : Z₀ ≤ Submodule.comap (B.ρ g).toLinearEquiv.toLinearMap Z₀ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨b,rfl⟩
    change B.ρ g (B.ρ b B.v) ∈ Z₀
    rw [← B.rep]
    exact hs _
  let r (g : G) : Module.End ℂ Z₀ :=
    ((B.ρ g).toLinearEquiv.toLinearMap.comp (Z₀).subtype).codRestrict Z₀
      (fun z => hstable g z.property)
  let ρ : G →* Module.End ℂ Z₀ :=
    { toFun := r
      map_one' := by
        ext z
        change B.ρ 1 z.val = z.val
        apply (B.ρ 1).injective
        rw [← B.rep,one_mul]
      map_mul' := fun g b => LinearMap.ext (fun z => Subtype.ext (B.rep g b z.val)) }
  have hj (g : G) (z : Z₀) : j (ρ g z) = act (I₀ g) (j z) := Subtype.ext (inter g z.val)
  have hr (g b : G) : ρ g (o b) = o (g*b) := Subtype.ext (B.rep g b B.v).symm
  let l := d.comp j
  have he (t : K) (z : Z₀) : l (ρ (N t) z) = τ w t * l z := by
    rw [LinearMap.comp_apply,hj,hd]; rfl
  have hl (t : K) (g : G) : l (o (N t*g)) = τ w t * l (o g) := by rw [← hr,he]
  have hn' : ∃ g, l (o g) ≠ 0 := by
    obtain ⟨g,hg⟩ := hn
    exact ⟨g,by rwa [LinearMap.comp_apply,ho]⟩
  obtain ⟨hne,ht,_⟩ := tt_spherical_smooth w B (τ w) hc Z₀ hs l hl hn' α rfl ha
  let ℓ := (l (o 1))⁻¹ • l
  have h1 : ℓ (o 1) = 1 := inv_mul_cancel₀ hne
  have hℓ (t : K) (z : Z₀) : ℓ (ρ (N t) z) = τ w t * ℓ z := by
    simp only [ℓ,LinearMap.smul_apply,smul_eq_mul,he]
    ring
  refine ⟨fun g => ℓ (o g),⟨Z₀,inferInstance,inferInstance,ρ,o 1,ℓ,j,?_,hj,?_,hℓ,.inl ?_⟩,ht⟩
  · change T (B.ρ 1 B.v) = u.val
    rw [B.fixed 1 (Subgroup.one_mem _),hu]
  · intro g; rw [hr,mul_one]
  intro f hf
  refine ⟨f (o 1),sub_eq_zero.mp (tt_good_unique w α ha B hc _ o (fun _ => rfl) ?_ ?_)⟩
  · intro t g
    rw [← hr]
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hf,hℓ]
    ring
  simp [h1]
end Cyclic


open scoped Filter in
omit [Countable F] [IsTotallyReal F] in
theorem tt_good_insert_continuous : Continuous (ttFiniteInsert w) := by
  let S : Set P := ({w} : Set P)ᶜ
  have hS : cofinite ≤ 𝓟 S := by rw [le_principal_iff,mem_cofinite]; simp [S]
  let f : G → RestrictedProduct (fun w : P => LocalPGL (fieldAt w)) unitAt (𝓟 S) :=
    fun x => ⟨fun j => ttFiniteInsert w x j,eventually_principal.mpr (by
      intro j hj
      change ttFiniteInsert w x j ∈ unitAt j
      rw [tt_finsert_other w j (show j ≠ w from hj)]
      exact (integralPGL _).one_mem)⟩
  have hf : Continuous f := by
    refine RestrictedProduct.continuous_rng_of_principal.mpr (continuous_pi fun j => ?_)
    change Continuous (fun g : G => ttFiniteInsert w g j)
    by_cases e : j = w
    · subst j; simp only [tt_finsert_same]; exact continuous_id
    simp only [tt_finsert_other _ _ e]; exact continuous_const
  exact (RestrictedProduct.continuous_inclusion hS).comp hf

attribute [local instance] projMeas projBorel
include L cover v axis vol in
theorem tt_good_omitted (hw : w ∉ E) (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1)
    (u : C) (unit : ‖u.val‖ = 1) (hc : u.val ∈ harmonicCuspSpace m η ξ s)
    (fix : ∀ k ∈ unitAt w, traceRight m η (I₀ k) u.val = u.val)
    (eig : (∫ y in sphericalSet w 1, traceRight m η (I₀ (pglAtHomeo w y)) u.val ∂sphericalHaar w) =
      ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) *
        ((2*(α:ℂ).re:ℝ):ℂ)) • u.val) :
    ∃ W : G → ℂ, TTPlaceRealization η I₀ N (τ w) u.val W ∧ MixedSphericalTable w W α := by
  have mul (g h : G) : I₀ (g*h) = I₀ g * I₀ h := by
    refine Prod.ext (Subtype.ext (funext fun j => ?_)) (one_mul _).symm
    change ttFiniteInsert w (g*h) j = ttFiniteInsert w g j * ttFiniteInsert w h j
    by_cases e : j = w
    · subst j; simp only [tt_finsert_same]
    simp only [tt_finsert_other _ _ e,one_mul]
  let B : GoodVector w (2*(α:ℂ).re) 1 :=
    { X := H
      ρ := fun g => traceRight m η (I₀ g)
      rep := fun g h z => by rw [mul,traceRight_mul]
      cont := fun z => (traceRight_continuous m η z).comp
        ((tt_good_insert_continuous w).prodMk continuous_const)
      v := u.val
      unit := unit
      fixed := fix
      kl := by
        intro _
        refine ⟨α,(α:ℂ)⁻¹,mul_inv_cancel₀ α.ne_zero,ww_unitary_trace α ha,?_⟩
        rw [Nat.cast_one,← Real.sqrt_eq_rpow,satake_step _ _ 0]
        simpa [satakeSum,add_comm,← ww_unitary_trace α ha] using eig }
  have cond₀ := mixed_trace_exact w
  rw [mixed_different_support E cover w hw] at cond₀
  obtain ⟨d,hd,hn⟩ := tt_cusp_slice η E L cover v ξ s axis vol w u
    (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)) hc
  exact tt_good_cyclic η w α ha B cond₀ LinearMap.id (fun _ _ => rfl) u rfl d hd hn


section Packet
open scoped InnerProductSpace
variable {ι : Type} {k : ℝ}
    {component : ∀ w (hw : w ∈ E), (ι → (L w hw).D.Ω)}
    {p : Finset ι} {n : InfinitePlace F → ℕ}
    (α : ι → FinitePlace F → ℂˣ)
local notation "S₀" => mixedPrimeSet E
local notation "Q" => Places S₀ k
variable (M : PacketModel E mixedTraceChar L component p (fun _ => 0)
    (fun i (a : Places (mixedPrimeSet E) k) => 2 * (α i (goodPlace a) : ℂ).re)
    η n (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (regular : M.ρ = traceRight (finitePGLHaar F) η) (i : p)
local notation "u₀" => (fun b : E => TracePlace.h (L (Subtype.val b) (Subtype.property b)) (component (Subtype.val b) (Subtype.property b) (Subtype.val i)))
local notation "y₀" => PacketModel.vector M i u₀

include regular in
theorem tt_good_insert (a : Q) :
    ∃ T : (M.good i a).X →ₗ[ℂ] H, T (M.good i a).v = y₀ ∧
      ∀ g z, T ((M.good i a).ρ g z) =
        traceRight m η (ttFiniteInsert (goodPlace a) g,1) (T z) := by
  let b := fun j => (M.good i j).v
  let c := fun j => (M.arch i j).v
  let D := fun z => M.pure i u₀ z c
  let r := (∏ w, ⟪u₀ w,u₀ w⟫_ℂ) * ∏ j, ⟪c j,c j⟫_ℂ
  have pair (z y) : ⟪D z,D y⟫_ℂ = r * ∏ j, ⟪z j,y j⟫_ℂ := by
    unfold D r
    rw [M.pair,mul_right_comm]
  let T := fun z => D (Function.update b a z)
  refine ⟨pairedInsertionMap (LinearMap.id (R:=ℂ)) T
    (fun z y => archInsertion_pair D pair b a z y),?_,?_⟩
  · change D (Function.update b a (b a)) = _
    rw [Function.update_eq_self]
    rfl
  intro g z
  let f := ttFiniteInsert (goodPlace a) g
  have hf : finiteTruncate (packetPlaces E S₀ k) f = f := by
    apply Subtype.ext
    funext w
    by_cases hw : w ∈ packetPlaces E S₀ k
    · exact truncate_inside _ _ _ hw
    have hn : w ≠ goodPlace a := by
      rintro rfl
      exact hw (mem_union_right _ (mem_image.mpr ⟨a,mem_univ _,rfl⟩))
    exact (truncate_outside _ _ _ hw).trans (tt_finsert_other _ _ hn g).symm
  have h := M.action i u₀ (Function.update b a z) c (f,1)
  simp only [hf,regular] at h
  change T _ = traceRight m η (f,1) (T z)
  refine Eq.trans ?_ h.symm
  unfold T D
  congr 1
  · funext w
    have hn : w.val ≠ goodPlace a := fun e => packet_good_out E
      (fun j => (mixed_prime_mem E j).symm) a (e ▸ w.property)
    simp only [f,tt_finsert_other _ _ hn,map_one,packetBad_one]
  · funext j
    by_cases hja : j = a
    · subst j; simp only [Function.update_self,f,tt_finsert_same]
    have hn : goodPlace j ≠ goodPlace a := fun e => hja (good_inj e)
    simp only [Function.update_of_ne hja,f,tt_finsert_other _ _ hn]
    apply ((M.good i j).ρ 1).injective
    rw [← (M.good i j).rep,one_mul]
  · funext j
    exact (M.arch i j).one_action.symm


include cover v axis vol regular in
theorem tt_good_packet (powers : M.AllPowers)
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
    ∀ w ∉ E, ∃ W : LocalPGL (fieldAt w) → ℂ,
      TTPlaceRealization η (fun g => (ttFiniteInsert w g,1)) (fun t => localClass (axisUnit t))
        (mixedTraceChar w) vec.val W ∧ MixedSphericalTable w W (α i.val w) := by
  intro vec smooth tail w hw
  let u : C := ⟨vec.val,smooth⟩
  have hc : u.val ∈ harmonicCuspSpace m η ξ s := inc vec.property.1
  have unit : ‖u.val‖ = 1 := by
    have h : ⟪u.val,u.val⟫_ℂ = 1 := packetShell_unit M A₀ regular
      (fun w => (mixed_prime_mem E w).mpr) low i.val i.property
    rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),h,RCLike.one_re,Real.sqrt_one]
  by_cases h : k < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
  · refine tt_good_omitted η E L cover v ξ s axis vol w hw _ (ha w hw) u unit hc ?_ (tail w hw h)
    intro g hg
    apply tt_omitted_fixed η E L A₀.wwLevel vec
    constructor
    · intro j _
      by_cases hj : j = w
      · subst j
        rwa [tt_finsert_same]
      rw [tt_finsert_other _ _ hj]
      exact (integralPGL _).one_mem
    change finiteProjection E (ttFiniteInsert w g) = 1
    funext j
    exact tt_finsert_other w j.val (fun e => hw (e ▸ j.property)) g
  let a : Q := ⟨w.maximalIdeal.asIdeal,w.maximalIdeal.ne_bot,w.maximalIdeal.isPrime,
    fun e => hw ((mixed_prime_mem E w).mp e),not_lt.mp h⟩
  have e : goodPlace a = w := FinitePlace.mk_maximalIdeal w
  rw [← e]
  have hout : goodPlace a ∉ E := e.symm ▸ hw
  have hcond := mixed_trace_exact (goodPlace a)
  rw [mixed_different_support E cover _ hout] at hcond
  obtain ⟨T,hT,hinter⟩ := tt_good_insert η E L α M regular i a
  obtain ⟨d,hd,hn⟩ := tt_cusp_slice η E L cover v ξ s axis vol (goodPlace a) u
    (norm_ne_zero_iff.mp (unit.trans_ne one_ne_zero)) hc
  have hu : T (M.good i a).v = u.val := hT.trans
    (M.shellIn_val A₀ regular (fun w => (mixed_prime_mem E w).mpr) low i.val i.property).symm
  exact tt_good_cyclic η (goodPlace a) _ (ha _ hout)
    ((M.good i a).atPower (powers i a) 1) hcond T hinter u hu d hd hn

end Packet
end QuadraticTwists.Hilbert.Hecke
