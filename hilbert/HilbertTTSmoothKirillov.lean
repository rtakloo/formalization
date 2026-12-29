import HilbertTTExceptionalRealization
import HilbertMixedMellinBands

/-! §24, lines 5441–5444. Choose canonical Kirillov representatives
on the punctured line, using only separate almost-everywhere dilation
identities. A change of representative preserves the trace place. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ComplexConjugate
attribute [local instance] localMeas localBorel localProper hHaar
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 50000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
variable (D : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
local notation "ν" => D.P.ν
local notation "μ" => localHaar w.maximalIdeal

theorem tt_unit_open : IsOpen (unitShell w) := by
  simpa [Metric.sphere,unitShell] using
    IsUltrametricDist.isOpen_sphere (0:K) (one_ne_zero : (1:ℝ) ≠ 0)

theorem tt_torus_positive (x : K) (hx : x ≠ 0) (U : Set K) (hu : IsOpen U) (h : x ∈ U) :
    ν U ≠ 0 := by
  let S := (fun y => x*y) ⁻¹' U
  have he : ν S = ν U := (D.H.inv x hx).measure_preimage hu.measurableSet.nullMeasurableSet
  rw [← he]
  have hs : IsOpen S := hu.preimage (continuous_const.mul continuous_id)
  have hm : μ (S ∩ unitShell w) ≠ 0 :=
    (hs.inter (tt_unit_open w)).measure_ne_zero _ ⟨1,by simpa [S],norm_one⟩
  have hq : (1:ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hi : ν (S ∩ unitShell w) ≠ 0 := by
    rw [← Measure.restrict_apply hs.measurableSet,D.H.density,Measure.smul_apply,
      Measure.restrict_apply hs.measurableSet,smul_eq_mul]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)))).ne' hm
  exact fun hz => hi (measure_mono_null Set.inter_subset_left hz)

def ttGerm (f : K → ℂ) (x : K) (c : ℂ) : Prop :=
  x ≠ 0 ∧ ∃ U : Set K, IsOpen U ∧ x ∈ U ∧ ∀ᵐ y ∂ν, y ∈ U → f y = c

def ttCanonical (f : K → ℂ) (x : K) : ℂ :=
  if h : ∃ c, ttGerm w D f x c then h.choose else f x

theorem tt_germ_value (f : K → ℂ) (x : K) (c : ℂ) (h : ttGerm w D f x c) :
    ttCanonical w D f x = c := by
  rw [ttCanonical,dif_pos (show ∃ c, ttGerm w D f x c from ⟨c,h⟩)]
  have p : ∃ c, ttGerm w D f x c := ⟨c,h⟩
  obtain ⟨hx,U,hu,hxU,hU⟩ := h
  obtain ⟨_,V,hv,hxV,hV⟩ := p.choose_spec
  obtain ⟨y,hy,hyV,hyU⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (tt_torus_positive w D x hx _ (hu.inter hv) ⟨hxU,hxV⟩)
    (ae_restrict_of_ae (hV.and hU))
  exact (hyV hy.2).symm.trans (hyU hy.1)

theorem tt_germ_constant (f : K → ℂ) (x : K) (c : ℂ) (h : ttGerm w D f x c) :
    ∀ᶠ y in 𝓝 x, ttCanonical w D f y = c := by
  obtain ⟨hx,U,hu,hxU,hU⟩ := h
  filter_upwards [hu.mem_nhds hxU,isOpen_ne.mem_nhds hx] with y hy hn
  exact tt_germ_value w D f y c ⟨hn,U,hu,hy,hU⟩

theorem tt_canonical_ae (f : K → ℂ) : ttCanonical w D f =ᵐ[ν] f := by
  let J := {x : K | ∃ c, ttGerm w D f x c}
  have ex (x : J) : ∃ U : Set K, IsOpen U ∧ x.val ∈ U ∧
      ∀ᵐ y ∂ν, y ∈ U → ttCanonical w D f y = f y := by
    obtain ⟨c,hc⟩ := x.property
    obtain ⟨V,hV,hv,hx⟩ := mem_nhds_iff.mp (tt_germ_constant w D f _ c hc)
    obtain ⟨_,U,hu,hxU,hU⟩ := hc
    refine ⟨V ∩ U,hv.inter hu,⟨hx,hxU⟩,?_⟩
    filter_upwards [hU] with y hy
    exact fun h => (show ttCanonical w D f y = c from hV h.1).trans (hy h.2).symm
  choose U ho hm ha using ex
  obtain ⟨T,ht,he⟩ := isOpen_iUnion_countable U ho
  filter_upwards [(ae_ball_iff ht).mpr (fun x _ => ha x)] with y hy
  by_cases h : y ∈ J
  · have h' : y ∈ ⋃ x ∈ T, U x := he.symm ▸ Set.mem_iUnion.mpr ⟨⟨y,h⟩,hm _⟩
    obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp h'
    exact hy x hx hxy
  exact dif_neg h

theorem tt_canonical_fixed (f : K → ℂ) (hf : IsLocallyConstant f) : ttCanonical w D f = f := by
  funext x
  by_cases hx : x = 0
  · exact dif_neg (fun ⟨_,h⟩ => h.1 hx)
  obtain ⟨V,hV,hv,hm⟩ := mem_nhds_iff.mp ((IsLocallyConstant.iff_eventually_eq _).mp hf x)
  exact tt_germ_value w D f x _ ⟨hx,V,hv,hm,Eventually.of_forall fun _ hy => hV hy⟩

theorem tt_germ_of_dilation (f : K → ℂ) (t : K) (ht : t ≠ 0)
    (A : K → ℂ) (ha : AEMeasurable A ν) (he : ∀ᶠ y in 𝓝 t, A y = f y)
    (hinv : ∀ᶠ a in 𝓝 (1:K), ∀ᵐ y ∂ν, f (a*y) = f y) :
    ∃ c, ttGerm w D f t c := by
  obtain ⟨V,hV,hv,hvt⟩ := mem_nhds_iff.mp he
  have hm : ∀ᶠ p in 𝓝 ((1:K),t), p.1*p.2 ∈ V :=
    (continuous_fst.mul continuous_snd).continuousAt.eventually
      (hv.mem_nhds (by simpa))
  rw [nhds_prod_eq] at hm
  obtain ⟨S,hs,T,hT,hh⟩ := mem_prod_iff.mp hm
  have hu : ∀ᶠ a in 𝓝 (1:K), a ∈ S ∧ a ≠ 0 ∧ ∀ᵐ y ∂ν, f (a*y) = f y :=
    (show ∀ᶠ a in 𝓝 (1:K), a ∈ S from hs).and
      ((show ∀ᶠ a in 𝓝 (1:K), a ≠ 0 from isOpen_ne.mem_nhds one_ne_zero).and hinv)
  obtain ⟨U,hU,uo,u1⟩ := mem_nhds_iff.mp hu
  obtain ⟨B,hB,bo,bt⟩ := mem_nhds_iff.mp
    (inter_mem hT (inter_mem (hv.mem_nhds hvt) (isOpen_ne.mem_nhds ht)))
  obtain ⟨b,mb,hmb⟩ := ha
  have hxy : ∀ᵐ a ∂ν, ∀ᵐ y ∂ν, (a ∈ U ∧ y ∈ B) → b (a*y) = b y := by
    apply Eventually.of_forall
    intro a
    by_cases h : a ∈ U
    · obtain ⟨hs',hne,hf⟩ := hU h
      filter_upwards [hf,hmb,(D.H.inv a hne).quasiMeasurePreserving.ae hmb]
        with y hy hy' hy''
      rintro ⟨_,hby⟩
      have hv' : a*y ∈ V := hh (show (a,y) ∈ S ×ˢ T from ⟨hs',(hB hby).1⟩)
      exact hy''.symm.trans ((hV hv').trans (hy.trans ((hV (hB hby).2.1).symm.trans hy')))
    exact Eventually.of_forall fun _ h' => False.elim (h h'.1)
  have hyx := (Measure.ae_ae_comm («μ»:=ν) («ν»:=ν)
    (p:=fun a y => (a ∈ U ∧ y ∈ B) → b (a*y) = b y) (by
      simp only [imp_iff_not_or]
      exact ((uo.prod bo).measurableSet.compl).union
        (measurableSet_eq_fun (mb.comp (measurable_fst.mul measurable_snd))
          (mb.comp measurable_snd)))).mp hxy
  let B₀ := B ∩ (fun y => y⁻¹*t) ⁻¹' U
  have hb₀ : B₀ ∈ 𝓝 t := inter_mem (bo.mem_nhds bt)
    (((continuousAt_id.inv₀ ht).mul continuousAt_const).preimage_mem_nhds
      (uo.mem_nhds (by simpa [ht])))
  obtain ⟨Z,hZ,zo,zt⟩ := mem_nhds_iff.mp hb₀
  obtain ⟨y,hy₀,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (tt_torus_positive w D t ht Z zo zt) (ae_restrict_of_ae hyx)
  have hy := (hZ hy₀).1
  have hn : y ≠ 0 := (hB hy).2.2
  let R := (fun z => y⁻¹*z) ⁻¹' U
  have hr : IsOpen R := uo.preimage (continuous_const.mul continuous_id)
  have hrt : t ∈ R := by
    change y⁻¹*t ∈ U
    exact (hZ hy₀).2
  refine ⟨b y,ht,V ∩ R,hv.inter hr,⟨hvt,hrt⟩,?_⟩
  filter_upwards [hmb,(D.H.inv y⁻¹ (inv_ne_zero hn)).quasiMeasurePreserving.ae h]
    with z hz he'
  intro hz'
  have e := he' ⟨hz'.2,hy⟩
  rw [mul_comm _ y,mul_inv_cancel_left₀ hn] at e
  exact (hV hz'.1).symm.trans (hz.trans e)

theorem tt_unit_indicator_lc : IsLocallyConstant (unitIndicator w) := by
  have hc : IsClosed (unitShell w) := isClosed_eq continuous_norm continuous_const
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases h : x ∈ unitShell w
  · filter_upwards [(tt_unit_open w).mem_nhds h] with y hy
    simp [unitIndicator,h,hy]
  filter_upwards [hc.isOpen_compl.mem_nhds (show x ∈ (unitShell w)ᶜ from h)] with y hy
  simp [unitIndicator,h,show y ∉ unitShell w from hy]

def ttCanonicalAction : KirillovAction w D.D D.ψ :=
  { D.P with
    W := fun i z => ttCanonical w D (D.P.W i z)
    product := by
      intro i a b
      refine (D.P.product i a b).congr ?_
      filter_upwards [tt_canonical_ae w D (D.P.W i a),tt_canonical_ae w D (D.P.W i b)] with x hx hy
      rw [hx,hy]
    iso := by
      intro i a b
      rw [D.P.iso]
      apply integral_congr_ae
      filter_upwards [tt_canonical_ae w D (D.P.W i a),tt_canonical_ae w D (D.P.W i b)] with x hx hy
      rw [hx,hy]
    action := by
      intro i y b
      filter_upwards [tt_canonical_ae w D (D.P.W i (D.D.ρ i (D.P.N y) b)),
        tt_canonical_ae w D (D.P.W i b),D.P.action i y b] with x hx hy h
      rw [hx,hy,h] }

theorem tt_canonical_shell (i : D.D.Ω) :
    (ttCanonicalAction w D).W i (D.h i) = unitIndicator w := by
  change ttCanonical w D (D.P.W i (D.h i)) = _
  rw [D.H.vector,tt_canonical_fixed w D _ (tt_unit_indicator_lc w)]

theorem tt_character_lc : IsLocallyConstant D.ψ := by
  have h := place_normalized_character w D (mixed_trace_exact w)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
  rw [Metric.mem_closedBall,dist_eq_norm] at hy
  have e := h.add (y-x) x
  rw [sub_add_cancel,h.trivial (y-x) (by rwa [pow_zero]),one_mul] at e
  exact e

def ttCanonicalPlace : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w) :=
  { D with
    P := ttCanonicalAction w D
    H := { D.H with
      vector := tt_canonical_shell w D
      action := by
        intro i b y
        rw [tt_canonical_shell]
        change ttCanonical w D (D.P.W i (D.D.ρ i (D.P.N b)⁻¹ (D.h i))) y = _
        rw [show D.P.W i (D.D.ρ i (D.P.N b)⁻¹ (D.h i)) =
          fun z => D.ψ (-b*z) * unitIndicator w z from funext fun z => by rw [D.H.action,D.H.vector]]
        exact congrFun (tt_canonical_fixed w D _
          (((tt_character_lc w D).comp_continuous (continuous_const.mul continuous_id)).mul
            (tt_unit_indicator_lc w))) y }
    dilate := by
      intro i y hy z
      rw [tt_canonical_shell]
      change ttCanonical w D (D.P.W i (D.D.ρ i
        (D.H.e (projAt w (deltaShiftRep w y hy)))⁻¹ (D.h i))) z = _
      have eq : D.P.W i (D.D.ρ i (D.H.e (projAt w (deltaShiftRep w y hy)))⁻¹ (D.h i)) =
          fun a => unitIndicator w (a/y) := by
        funext a
        exact (D.dilate i y hy a).trans (congrFun (D.H.vector i) _)
      rw [eq]
      exact congrFun (tt_canonical_fixed w D _
        ((tt_unit_indicator_lc w).comp_continuous (continuous_id.div_const y))) z }

variable (i : D.D.Ω)
local notation "r" => D.D.ρ i
local notation "h₀" => D.h i
local notation "W" => D.P.W i
local notation "e" => originalEquiv w D
local notation "a₀" => (fun y : Kˣ => localClass (mellinUnit y))

theorem tt_canonical_lc (smooth : ∀ᶠ k in 𝓝 (1:D.D.G), r k h₀ = h₀)
    (dilate : ∀ (u : Kˣ) (g : D.D.G), ∀ᵐ x ∂ν,
      W (r (e (a₀ u)) (r g h₀)) x = W (r g h₀) (u.val*x))
    (g : D.D.G) :
    IsLocallyConstant (fun y : Kˣ =>
      (ttCanonicalPlace w D).P.W i (r g h₀) y.val) := by
  have hi : ∀ᶠ a in 𝓝 (1:K), ∀ᵐ y ∂ν, W (r g h₀) (a*y) = W (r g h₀) y := by
    rw [← Units.val_one (α:=K),← (IsOpenUnits.isOpenEmbedding_unitsVal (M:=K)).map_nhds_eq,
      Filter.eventually_map]
    have hc : Continuous (fun a : Kˣ => g⁻¹ * e (a₀ a) * g) :=
      (continuous_const.mul ((originalEquiv w D).continuous.comp mixed_diagonal_continuous)).mul
        continuous_const
    have ht : Tendsto (fun a : Kˣ => g⁻¹ * e (a₀ a) * g) (𝓝 1) (𝓝 1) := by
      simpa [mixed_mellin_one] using hc.tendsto 1
    filter_upwards [ht.eventually smooth] with a ha
    have hh : r (e (a₀ a)) (r g h₀) = r g h₀ := by
      have hz := congrArg (r g) ha
      rw [← D.D.rep,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,D.D.rep] at hz
      exact hz
    filter_upwards [dilate a g] with y hy
    rw [← hy,hh]
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  let b := r (e (a₀ t⁻¹)) h₀
  have hb : ∀ᶠ y in 𝓝 t.val, W b y = 1 := by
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
    have ho : ∀ᶠ y in 𝓝 t.val, y / t.val ∈ unitShell w :=
      (continuous_id.div_const t.val).continuousAt.eventually
        ((tt_unit_open w).mem_nhds (by change t.val / t.val ∈ unitShell w
                                       rw [div_self t.ne_zero]; exact norm_one))
    filter_upwards [ho] with y hy
    unfold b
    rw [hs]
    exact (D.dilate i t.val t.ne_zero y).trans ((congrFun (D.H.vector i) _).trans
      (Set.indicator_of_mem hy _))
  obtain ⟨c,hc⟩ := tt_germ_of_dilation w D (W (r g h₀)) t.val t.ne_zero _
    (D.P.product i b (r g h₀)).aemeasurable (by
      filter_upwards [hb] with y hy
      rw [hy,map_one,one_mul]) hi
  filter_upwards [Units.continuous_val.continuousAt.eventually
    (tt_germ_constant w D _ _ c hc)] with y hy
  exact hy.trans (tt_germ_value w D _ _ c hc).symm


theorem tt_canonical_diag (smooth : ∀ᶠ k in 𝓝 (1:D.D.G), r k h₀ = h₀)
    (dilate : ∀ (u : Kˣ) (g : D.D.G), ∀ᵐ x ∂ν,
      W (r (e (a₀ u)) (r g h₀)) x = W (r g h₀) (u.val*x))
    (u : Kˣ) (g : D.D.G) (t : Kˣ) :
    (ttCanonicalPlace w D).P.W i (r (e (a₀ u)) (r g h₀)) t.val =
      (ttCanonicalPlace w D).P.W i (r g h₀) (u.val*t.val) := by
  let A := ttCanonical w D (W (r (e (a₀ u)) (r g h₀)))
  let B := ttCanonical w D (W (r g h₀))
  have hab : ∀ᵐ x ∂ν, A x = B (u.val*x) := by
    filter_upwards [tt_canonical_ae w D (W (r (e (a₀ u)) (r g h₀))),dilate u g,
      (D.H.inv u.val u.ne_zero).quasiMeasurePreserving.ae
        (tt_canonical_ae w D (W (r g h₀)))] with x hx hy hz
    exact hx.trans (hy.trans hz.symm)
  have ha : IsLocallyConstant (fun y : Kˣ => A y.val) := by
    unfold A
    rw [← D.D.rep]
    exact tt_canonical_lc w D i smooth dilate _
  have hb : IsLocallyConstant (fun y : Kˣ => B (u.val*y.val)) :=
    (tt_canonical_lc w D i smooth dilate g).comp_continuous (continuous_const.mul continuous_id)
  have he : ∀ᶠ x in 𝓝 t.val, A x = A t.val ∧ B (u.val*x) = B (u.val*t.val) := by
    rw [← (IsOpenUnits.isOpenEmbedding_unitsVal (M:=K)).map_nhds_eq t,Filter.eventually_map]
    exact ((IsLocallyConstant.iff_eventually_eq _).mp ha t).and
      ((IsLocallyConstant.iff_eventually_eq _).mp hb t)
  obtain ⟨U,hU,ho,ht⟩ := mem_nhds_iff.mp he
  obtain ⟨z,hz,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (tt_torus_positive w D t.val t.ne_zero U ho ht) (ae_restrict_of_ae hab)
  exact (hU hz).1.symm.trans (h.trans (hU hz).2)

end QuadraticTwists.Hilbert.Hecke
