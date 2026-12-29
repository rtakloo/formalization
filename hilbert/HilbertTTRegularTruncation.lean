import HilbertTTSpectralTruncation
import HilbertTTRegularChange
import HilbertOrbitSummable

/-! §26, lines 5843–5862. The regular periodization on the product of
two idèle domains uses the coordinates of regdef (lines 5785–5794).
Write the first split torus variable as x and the second as z. The
regular integrand at (x,z) has entries (z/x,t/x;z,1). Its integral
becomes regdef under (x,z) ↦ (x,z/x), only after removing the first
cutoff. The originally untruncated second variable has no cutoff.
The proof uses the fundamental-domain argument of HilbertGlobalUnfold
and the regular class coordinates of HilbertTTRegularClass. -/

noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ENNReal Pointwise
attribute [local instance] mixedIdeleMeas mixedIdeleBorel mixedTorusAction mixedTorusVAdd
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable finiteGroupTop
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "Y" => mellinClass F
local notation "A" => AdeleRing (𝓞 F) F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "G" => (Additive Fˣ × Additive Fˣ)
local notation "B" => {t : F // t ≠ 0 ∧ t ≠ 1}
local notation "ι" => algebraMap F A

local instance ttDomainAction : AddAction G (U × U) where
  vadd g p := (g.1 +ᵥ p.1,g.2 +ᵥ p.2)
  zero_vadd p := Prod.ext (zero_vadd (Additive Fˣ) p.1) (zero_vadd (Additive Fˣ) p.2)
  add_vadd g h p := Prod.ext (add_vadd g.1 h.1 p.1) (add_vadd g.2 h.2 p.2)

theorem tt_square_domain {ξ : Measure U} {u : Set U}
    (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ) :
    IsAddFundamentalDomain G (u ×ˢ u) (ξ.prod ξ) := by
  refine ⟨hu.nullMeasurableSet.prod hu.nullMeasurableSet,?_,?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu.ae_covers,
       Measure.quasiMeasurePreserving_snd.ae hu.ae_covers] with p hp hq
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨(a,b),ha,hb⟩
  intro a b hab
  by_cases hf : a.1 = b.1
  · have he : a.2 ≠ b.2 := fun e => hab (Prod.ext hf e)
    have hm (x : G) : x +ᵥ (u ×ˢ u) ⊆ Prod.snd ⁻¹' ((fun z : U => Units.map (ι).toMonoidHom x.2.toMul * z) '' u) := by
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨y.2,hy.2,rfl⟩
    exact ((hu.aedisjoint he).preimage Measure.quasiMeasurePreserving_snd).mono (hm _) (hm _)
  have hm (x : G) : x +ᵥ (u ×ˢ u) ⊆ Prod.fst ⁻¹' ((fun z : U => Units.map (ι).toMonoidHom x.1.toMul * z) '' u) := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y.1,hy.1,rfl⟩
  exact ((hu.aedisjoint hf).preimage Measure.quasiMeasurePreserving_fst).mono (hm _) (hm _)

def ttDomainRegular (f : Matrix (Fin 2) (Fin 2) A → ℂ) (t : B) (p : U × U) : ℂ :=
  f (ttRegularMatrix (ι t.val) (p.1⁻¹,p.2))

def ttPeriodRegular (f : Matrix (Fin 2) (Fin 2) A → ℂ) (p : U × U) : ℂ :=
  ∑' r : B × G, ttDomainRegular f r.1 (r.2 +ᵥ p)

variable [IsTotallyReal F] [Countable F]
    (ξ : Measure (AdeleRing (𝓞 F) F)ˣ) [ξ.IsHaarMeasure]
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ)
    (f : Matrix (Fin 2) (Fin 2) (AdeleRing (𝓞 F) F) → ℂ)

include hu in
theorem tt_regular_periodization
    (hi : ∀ t : B, Integrable (ttDomainRegular f t) (ξ.prod ξ))
    (hm : Summable fun t : B => ∫ p, ‖ttDomainRegular f t p‖ ∂ξ.prod ξ) :
    let ν := (ξ.prod ξ).restrict (u ×ˢ u)
    (∀ᵐ p ∂ν, Summable fun r : B × G => ttDomainRegular f r.1 (r.2 +ᵥ p)) ∧
    Integrable (ttPeriodRegular f) ν ∧
    (∫ p, ttPeriodRegular f p ∂ν) = ∑' t : B, ∫ p, ttDomainRegular f t p ∂ξ.prod ξ := by
  intro ν
  letI := mixed_idele_sigma_finite ξ
  letI : Countable Fˣ := Function.Injective.countable
    ((fun _ _ e => Units.ext e) : Function.Injective (Units.val : Fˣ → F))
  letI : Countable (Additive Fˣ) := (Additive.toMul : Additive Fˣ ≃ Fˣ).injective.countable
  letI : MeasurableSpace G := ⊤
  have mp (g : G) : MeasurePreserving (fun p : U × U => g +ᵥ p) (ξ.prod ξ) (ξ.prod ξ) :=
    (measurePreserving_mul_left ξ (Units.map (ι).toMonoidHom g.1.toMul)).prod
      (measurePreserving_mul_left ξ (Units.map (ι).toMonoidHom g.2.toMul))
  letI : MeasurableConstVAdd G (U × U) := ⟨fun g => (mp g).measurable⟩
  letI : MeasurableVAdd G (U × U) := ⟨fun _ => measurable_of_countable _⟩
  letI : VAddInvariantMeasure G (U × U) (ξ.prod ξ) :=
    ⟨fun g a h => (mp g).measure_preimage h.nullMeasurableSet⟩
  have h := tt_square_domain hu
  refine ⟨unfold_summable_ae h _ hi hm,?_,unfold_orbits h _ hi hm⟩
  let v := fun r : B × G => fun p : U × U => ttDomainRegular f r.1 (r.2 +ᵥ p)
  have hv (r : B × G) : Integrable (v r) ν :=
    (((mp r.2).integrable_comp (hi r.1).aestronglyMeasurable).mpr (hi r.1)).integrableOn
  refine absolute_series v hv ?_
  refine (summable_prod_of_nonneg (fun r => integral_nonneg fun _ => norm_nonneg _)).mpr ⟨?_,?_⟩
  · intro t
    have ht : Summable (fun g : G => (∫⁻ p in u ×ˢ u, ‖ttDomainRegular f t (g +ᵥ p)‖ₑ ∂ξ.prod ξ).toReal) :=
      ENNReal.summable_toReal (by
        rw [← h.lintegral_eq_tsum'' (fun p => ‖ttDomainRegular f t p‖ₑ)]
        exact (hi t).hasFiniteIntegral.ne)
    exact ht.congr (fun g => (integral_norm_eq_lintegral_enorm
      (hv (t,g)).aestronglyMeasurable).symm)
  · exact hm.congr fun t => h.integral_eq_tsum'' _ (hi t).norm


def ttRegdef (f : Matrix (Fin 2) (Fin 2) A → ℂ) (t : B) (p : U × U) : ℂ :=
  f (ttBefore (ι t.val) p)

open IsDedekindDomain
local notation "Q" => HeightOneSpectrum (𝓞 F)

/-- Supply joint measurability of idèle multiplication for the shear
by second countability of the restricted product and the unit graph. -/
theorem tt_idele_countable : SecondCountableTopology U := by
  letI : Countable (FinitePlace F) := finite_places_countable F
  letI : Countable Q := (FinitePlace.equivHeightOneSpectrum (K:=F)).symm.injective.countable
  letI : ∀ w : Q, ProperSpace (w.adicCompletion F) := fun w => completion_proper w
  letI : ∀ w : Q, SecondCountableTopology (w.adicCompletion F) := fun _ => inferInstance
  letI : SecondCountableTopology (FiniteAdeleRing (𝓞 F) F) :=
    restricted_countable (R := fun w : Q => w.adicCompletion F)
      (fun _ => Valued.valuationSubring_isOpen _)
  letI : ∀ j : InfinitePlace F, SecondCountableTopology j.Completion := fun j =>
    (InfinitePlace.Completion.isometryEquivRealOfIsReal
      (IsTotallyReal.isReal j)).isometry.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology A := by
    unfold AdeleRing InfiniteAdeleRing
    infer_instance
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing FiniteAdeleRing
    infer_instance
  exact (mixed_units_closed (M:=A)).isEmbedding.secondCountableTopology


theorem tt_regular_shear (t : B) :
    (Integrable (ttDomainRegular f t) (ξ.prod ξ) ↔ Integrable (ttRegdef f t) (ξ.prod ξ)) ∧
    (∫ p, ttDomainRegular f t p ∂ξ.prod ξ) = (∫ p, ttRegdef f t p ∂ξ.prod ξ) ∧
    (∫ p, ‖ttDomainRegular f t p‖ ∂ξ.prod ξ) = ∫ p, ‖ttRegdef f t p‖ ∂ξ.prod ξ := by
  letI := mixed_idele_sigma_finite ξ
  letI := tt_idele_countable (F:=F)
  have h : MeasurePreserving (MeasurableEquiv.shearMulRight U) (ξ.prod ξ) (ξ.prod ξ) :=
    measurePreserving_prod_mul ξ ξ
  have e : ttRegdef f t = ttDomainRegular f t ∘ MeasurableEquiv.shearMulRight U := by
    funext p
    exact congrArg f (ttRegularMatrix_change (ι t.val) p).symm
  rw [e]
  exact ⟨(h.integrable_comp_emb (MeasurableEquiv.shearMulRight U).measurableEmbedding).symm,
    (h.integral_comp' _).symm,(h.integral_comp' (fun p => ‖ttDomainRegular f t p‖)).symm⟩

def ttWindowLift (T : ℝ) : Set (U × U) :=
  (fun p : U × U => (p.1 : Y)) ⁻¹' ttTorusWindow (F:=F) T

include hu in
theorem tt_regular_truncation
    (hi : ∀ t : B, Integrable (ttRegdef f t) (ξ.prod ξ))
    (hm : Summable fun t : B => ∫ p, ‖ttRegdef f t p‖ ∂ξ.prod ξ) :
    let ν := (ξ.prod ξ).restrict (u ×ˢ u)
    (∀ᵐ p ∂ν, Summable fun r : B × G => ttDomainRegular f r.1 (r.2 +ᵥ p)) ∧
    Integrable (ttPeriodRegular f) ν ∧
    Tendsto (fun T => ∫ p in ttWindowLift (F:=F) T, ttPeriodRegular f p ∂ν)
      atTop (𝓝 (∑' t : B, ∫ p, ttRegdef f t p ∂ξ.prod ξ)) := by
  intro ν
  obtain ⟨ha,hg,he⟩ := tt_regular_periodization ξ u hu f
    (fun t => (tt_regular_shear ξ f t).1.mpr (hi t))
    (hm.congr fun t => (tt_regular_shear ξ f t).2.2.symm)
  have eq := he.trans (tsum_congr fun t => (tt_regular_shear ξ f t).2.1)
  refine ⟨ha,hg,?_⟩
  rw [← eq]
  have hs (T) : MeasurableSet (ttWindowLift (F:=F) T) :=
    (tt_torus_measurable T).preimage (QuotientGroup.measurable_coe.comp measurable_fst)
  simp_rw [← integral_indicator (hs _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖ttPeriodRegular f p‖)
    (Eventually.of_forall fun T => hg.aestronglyMeasurable.indicator (hs T))
    (Eventually.of_forall fun T => Eventually.of_forall fun p => ?_) hg.norm
    (Eventually.of_forall fun p => ?_)
  · by_cases hp : p ∈ ttWindowLift (F:=F) T
    · rw [Set.indicator_of_mem hp]
    rw [Set.indicator_of_not_mem hp,norm_zero]
    exact norm_nonneg _
  · apply tendsto_const_nhds.congr'
    filter_upwards [tt_torus_exhaust (F:=F) (p.1 : Y)] with T hT
    exact (Set.indicator_of_mem (show p ∈ ttWindowLift (F:=F) T from hT) _).symm


/- Use the same closed first window as the spectral kernel. This is a
pullback of the truncated quotient integral, not a fundamental domain
assertion for a truncated orbit. -/
theorem tt_window_pullback (K : Y × Y → ℂ) (T : ℝ) :
    let q := fun x : U => (x : Y)
    let dm := (ξ.restrict u).map q
    let μ := (dm.restrict (ttTorusWindow (F:=F) T)).prod dm
    let ν := ((ξ.prod ξ).restrict (u ×ˢ u)).restrict (ttWindowLift (F:=F) T)
    Integrable K μ →
    Integrable (K ∘ Prod.map q q) ν ∧
    (∫ p, K p ∂μ) = ∫ p, K (Prod.map q q p) ∂ν := by
  intro q dm μ ν hK
  letI := mixed_idele_sigma_finite ξ
  have hq : Measurable q := QuotientGroup.measurable_coe
  have h : dm.prod dm = ((ξ.prod ξ).restrict (u ×ˢ u)).map (Prod.map q q) := by
    rw [← Measure.prod_restrict,← Measure.map_prod_map _ _ hq hq]
  have e : μ = ν.map (Prod.map q q) := by
    have e' : μ = (dm.prod dm).restrict (ttTorusWindow (F:=F) T ×ˢ (Set.univ : Set Y)) := by
      rw [← Measure.prod_restrict,Measure.restrict_univ]
    rw [e',h,Measure.restrict_map (hq.prodMap hq) ((tt_torus_measurable T).prod MeasurableSet.univ)]
    have hw : Prod.map q q ⁻¹' (ttTorusWindow (F:=F) T ×ˢ (Set.univ : Set Y)) =
        ttWindowLift (F:=F) T := by
      ext p
      exact and_iff_left (Set.mem_univ _)
    rw [hw]
  rw [e] at hK ⊢
  exact ⟨hK.comp_measurable (hq.prodMap hq),
    integral_map (hq.prodMap hq).aemeasurable hK.aestronglyMeasurable⟩

/- Extract the regular term from a pointwise decomposition at fixed T.
The two translates are retained as a pair. No individual limit for
either upper or lower unipotent series is needed. -/
include hu in
theorem tt_window_comparison
    (hi : ∀ t : B, Integrable (ttRegdef f t) (ξ.prod ξ))
    (hm : Summable fun t : B => ∫ p, ‖ttRegdef f t p‖ ∂ξ.prod ξ)
    (K : Y × Y → ℂ) (S W : U × U → ℂ) (D L : ℂ) :
    let q := fun x : U => (x : Y)
    let dm := (ξ.restrict u).map q
    let μ := fun T => (dm.restrict (ttTorusWindow (F:=F) T)).prod dm
    let ν := fun T => ((ξ.prod ξ).restrict (u ×ˢ u)).restrict (ttWindowLift (F:=F) T)
    (∀ T, Integrable K (μ T)) →
    Tendsto (fun T => (∫ p, K p ∂μ T) / D) atTop (𝓝 L) →
    (∀ T, ∀ᵐ p ∂ν T, K (Prod.map q q p) = ttPeriodRegular f p + (S p + W p)) →
    (∀ T, Integrable (fun p => S p + W p) (ν T)) ∧
    Tendsto (fun T => (∫ p, S p + W p ∂ν T) / D)
      atTop (𝓝 (L - (∑' t : B, ∫ p, ttRegdef f t p ∂ξ.prod ξ) / D)) := by
  intro q dm μ ν hk hl split
  obtain ⟨_,hg,ht⟩ := tt_regular_truncation ξ u hu f hi hm
  have he (T) : (K ∘ Prod.map q q - ttPeriodRegular f) =ᵐ[ν T] fun p => S p + W p := by
    filter_upwards [split T] with p hp
    simp only [Pi.sub_apply,Function.comp_apply,hp,add_sub_cancel_left]
  constructor
  · intro T
    exact (((tt_window_pullback ξ u K T (hk T)).1.sub hg.restrict)).congr (he T)
  refine (hl.sub (ht.div_const D)).congr' (Eventually.of_forall fun T => ?_)
  obtain ⟨hi',he'⟩ := tt_window_pullback ξ u K T (hk T)
  rw [he',← sub_div]
  exact congrArg (· / D) ((integral_sub' hi' hg.restrict).symm.trans (integral_congr_ae (he T)))

end QuadraticTwists.Hilbert.Hecke
