import HilbertTTRadialPeriod
import HilbertPeriodicIntegral
import HilbertRestrictedWindow
import HilbertProductMeas
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# §26, TeX lines 5923–5946. Fourier uniqueness for the Poisson step

Use separation by trace characters on the compact additive quotient.
The span argument follows Mathlib's UnitAddTorus.span_mFourier_closure_eq_top.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F A
local notation "Ψ" => (mixedDomainChar (F:=F) mixedTraceChar)
local notation "H" => AddMonoidHom.range (RingHom.toAddMonoidHom ι)
local notation "X" => (A ⧸ H)
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def ttTraceMode (a : F) : C(X, ℂ) :=
  ⟨(trace_frequency_quotient a).choose,(trace_frequency_quotient a).choose_spec.1⟩

theorem tt_trace_mode (a : F) (x : A) : ttTraceMode a x = Ψ (ι a*x) :=
  (trace_frequency_quotient a).choose_spec.2 x

open Algebra Submodule Set in
theorem tt_trace_dense [CompactSpace X]
    (sep : ∀ x : A, (∀ a : F, Ψ (ι a*x) = 1) → ∃ b : F, ι b = x) :
    (span ℂ (range (ttTraceMode (F:=F)))).topologicalClosure = ⊤ := by
  have h := mixed_global_trace (Classical.arbitrary (InfinitePlace F))
  have h0 : Ψ 0 = 1 := by simpa using mixed_trace_diagonal (0:F)
  let S : StarSubalgebra ℂ C(X, ℂ) := {
    toSubalgebra := Algebra.adjoin ℂ (range ttTraceMode)
    star_mem' := by
      show Algebra.adjoin ℂ (range ttTraceMode) ≤ star (Algebra.adjoin ℂ (range ttTraceMode))
      refine adjoin_le ?_
      rintro _ ⟨a,rfl⟩
      refine subset_adjoin ⟨-a,?_⟩
      ext1 x
      induction x using QuotientAddGroup.induction_on with
      | _ x =>
        change ttTraceMode (-a) (x:X) = star (ttTraceMode a (x:X))
        rw [tt_trace_mode,tt_trace_mode,map_neg,neg_mul]
        simpa only [zero_sub,h0,one_mul] using h.2.2.2.2 0 (ι a*x) }
  have he : S.toSubalgebra.toSubmodule = span ℂ (range (ttTraceMode (F:=F))) := by
    apply adjoin_eq_span_of_subset
    refine .trans (fun x ↦ Submonoid.closure_induction (fun _ ↦ id) ⟨0, ?_⟩ ?_) subset_span
    · ext1 x
      induction x using QuotientAddGroup.induction_on with
      | _ x => rw [tt_trace_mode,map_zero,zero_mul,h0,ContinuousMap.one_apply]
    rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    refine ⟨a+b,?_⟩
    ext1 x
    induction x using QuotientAddGroup.induction_on with
    | _ x => simp only [ContinuousMap.mul_apply,tt_trace_mode,map_add,add_mul,h.1]
  have hs : S.SeparatesPoints := by
    intro x y hxy
    induction x using QuotientAddGroup.induction_on with
    | _ x =>
      induction y using QuotientAddGroup.induction_on with
      | _ y =>
        have hn : ∃ a : F, Ψ (ι a*x) ≠ Ψ (ι a*y) := by
          apply Classical.byContradiction
          intro heq
          push_neg at heq
          apply hxy
          apply QuotientAddGroup.eq_iff_sub_mem.mpr
          apply sep
          intro a
          rw [mul_sub,h.2.2.2.2,heq,← h.2.2.2.2,sub_self,h0]
        obtain ⟨a,ha⟩ := hn
        refine ⟨_,⟨ttTraceMode a,subset_adjoin ⟨a,rfl⟩,rfl⟩,?_⟩
        simpa only [tt_trace_mode] using (show ttTraceMode a x ≠ ttTraceMode a y by
          rw [tt_trace_mode,tt_trace_mode]; exact ha)
  rw [← he]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs)


theorem tt_trace_test_zero [CompactSpace X]
    (sep : ∀ x : A, (∀ a : F, Ψ (ι a*x) = 1) → ∃ b : F, ι b = x)
    (ν : Measure A) (D : A → ℂ) (hi : Integrable D ν)
    (hz : ∀ a : F, (∫ x, Ψ (ι a*x) * D x ∂ν) = 0) (g : C(X, ℂ)) :
    (∫ x, g x * D x ∂ν) = 0 := by
  let B := fun (f : C(X, ℂ)) (x : A) => f x * D x
  have hm (f : C(X, ℂ)) : AEStronglyMeasurable (B f) ν :=
    (f.continuous.comp QuotientAddGroup.continuous_mk).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  have hint (f : C(X, ℂ)) : Integrable (B f) ν :=
    (hi.norm.const_mul ‖f‖).mono' (hm f) (Eventually.of_forall fun x => by
      unfold B; rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _))
  have hc : Continuous (fun f => ∫ x, B f x ∂ν) := by
    rw [continuous_iff_continuousAt]
    intro f
    refine continuousAt_of_dominated (Eventually.of_forall hm) ?_
      (hi.norm.const_mul (‖f‖+1)) (Eventually.of_forall fun x =>
        ((continuous_eval_const (x:X)).mul continuous_const).continuousAt)
    filter_upwards [continuous_norm.continuousAt.eventually
      (gt_mem_nhds (lt_add_one ‖f‖))] with p hp
    refine Eventually.of_forall fun x => ?_
    unfold B
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((p.norm_coe_le_norm _).trans (le_of_lt hp))
      (norm_nonneg _)
  have hg : g ∈ closure (↑(Submodule.span ℂ (Set.range (ttTraceMode (F:=F)))) :
      Set C(X, ℂ)) := by
    change g ∈ (Submodule.span ℂ (Set.range (ttTraceMode (F:=F)))).topologicalClosure
    rw [tt_trace_dense sep]
    exact Submodule.mem_top
  refine closure_minimal (t := {p | (∫ x, B p x ∂ν) = 0}) ?_
    (isClosed_eq hc continuous_const) hg
  intro p hp
  change (∫ x, B p x ∂ν) = 0
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a,rfl⟩ := hp
    simp only [B,tt_trace_mode]
    exact hz a
  | zero => simp [B]
  | add p q _ _ h1 h2 =>
    have he : B (p+q) = fun x => B p x + B q x := by
      funext x
      simp [B,add_mul]
    rw [he,integral_add (hint p) (hint q),h1,h2,add_zero]
  | smul c p _ h1 =>
    have he : B (c • p) = fun x => c * B p x := by
      funext x
      simp [B,mul_assoc]
    rw [he,integral_const_mul,h1,mul_zero]

variable [Countable F] {μ : Measure (AdeleRing (𝓞 F) F)} [μ.IsAddHaarMeasure] [μ.Regular] {s : Set (AdeleRing (𝓞 F) F)}

omit [IsTotallyReal F] in
theorem tt_trace_compact (hs : IsAddFundamentalDomain F s μ)
    (vol : (μ.restrict s).real Set.univ = 1) : CompactSpace X := by
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  obtain ⟨K,hk,hK⟩ := periodic_cover hs vol
    (fun a x y => (add_assoc (ι a) x y).symm)
  have he : (fun x : A => (x:X)) '' K = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    induction x using QuotientAddGroup.induction_on with
    | _ x =>
      obtain ⟨a,ha⟩ := hK x
      refine ⟨ι a + x,ha,QuotientAddGroup.eq_iff_sub_mem.mpr ⟨a,?_⟩⟩
      change ι a = ι a+x-x
      rw [add_sub_cancel_right]
  exact ⟨he ▸ hk.image (QuotientAddGroup.continuous_mk (N:=H))⟩

theorem tt_trace_unique (hs : IsAddFundamentalDomain F s μ)
    (vol : (μ.restrict s).real Set.univ = 1)
    (sep : ∀ x : A, (∀ a : F, Ψ (ι a*x) = 1) → ∃ b : F, ι b = x)
    (P Q : A → ℂ) (hP : Continuous P) (hQ : Continuous Q)
    (p : ∀ a : F, ∀ x, P (ι a+x) = P x) (q : ∀ a : F, ∀ x, Q (ι a+x) = Q x)
    (hz : ∀ a : F, (∫ x in s, Ψ (ι a*x) * P x ∂μ) =
        ∫ x in s, Ψ (ι a*x) * Q x ∂μ) : P = Q := by
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  letI := tt_trace_compact hs vol
  have shift : ∀ (a : F) (x y : A), a +ᵥ (x+y) = (a +ᵥ x)+y :=
    fun a x y => (add_assoc (ι a) x y).symm
  let D := fun x => P x - Q x
  have hd : Continuous D := hP.sub hQ
  have hp (a : F) (x : A) : D (ι a+x) = D x := by simp [D,p,q]
  let g : X → ℂ := Quotient.lift (fun x => star (D x)) (by
    intro x y h
    have he : (x:X) = y := Quotient.sound h
    obtain ⟨a,ha⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
    change ι a = x-y at ha
    change star (D x) = star (D y)
    rw [← hp a y,ha,sub_add_cancel])
  have hg : Continuous g := (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr hd.star
  have ih : Integrable D (μ.restrict s) := periodic_integrable hs vol shift hd hp
  have it (R : A → ℂ) (hr : Continuous R) (h : ∀ b : F, ∀ x, R (ι b+x) = R x)
      (a : F) : Integrable (fun x => Ψ (ι a*x) * R x) (μ.restrict s) := by
    refine periodic_integrable hs vol shift
      ((trace_character_continuous.comp (continuous_const.mul continuous_id)).mul hr) ?_
    intro b x
    change Ψ (ι a*(ι b+x)) * R (ι b+x) = _
    rw [h,add_comm (ι b),trace_frequency_period]
  have iz (a : F) : (∫ x in s, Ψ (ι a*x) * D x ∂μ) = 0 := by
    simp only [D,mul_sub]
    rw [integral_sub (it _ hP p a) (it _ hQ q a),hz,sub_self]
  let R := fun x => star (D x) * D x
  have ir : Integrable R (μ.restrict s) :=
    periodic_integrable hs vol shift (hd.star.mul hd) (fun a x => by
      change star (D (ι a+x)) * D (ι a+x) = _
      rw [hp])
  have er : (∫ x in s, R x ∂μ) = 0 := tt_trace_test_zero sep _ D ih iz ⟨g,hg⟩
  have hr (x) : (R x).re = ‖D x‖^2 := by
    change (starRingEnd ℂ (D x) * D x).re = _
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have h0 : (fun x => (R x).re) =ᵐ[μ.restrict s] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => by
      change 0 ≤ (R x).re; rw [hr]; exact sq_nonneg _) ir.re).mp
      (by rw [integral_re ir,er]; rfl)
  have h1 : ∀ᵐ x ∂μ, x ∈ s → D x = 0 := by
    apply (ae_restrict_iff'₀ hs.nullMeasurableSet).mp
    filter_upwards [h0] with x hx
    change (R x).re = 0 at hx
    rwa [hr,sq_eq_zero_iff,norm_eq_zero] at hx
  have h2 : ∀ᵐ x ∂μ, ∀ a : F, a +ᵥ x ∈ s → D (a +ᵥ x) = 0 :=
    ae_all_iff.mpr fun a => (measurePreserving_vadd a μ).quasiMeasurePreserving.ae h1
  refine Measure.eq_of_ae_eq (μ:=μ) ?_ hP hQ
  filter_upwards [hs.ae_covers,h2] with x hx hx'
  obtain ⟨a,ha⟩ := hx
  exact sub_eq_zero.mp ((hp a x).symm.trans (hx' a ha))


attribute [local instance] ttAfMeas ttAfBorel
local notation "Af" => IsDedekindDomain.FiniteAdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F

open IsDedekindDomain
local notation "W" => HeightOneSpectrum (𝓞 F)

/-- Second countability as in tt_idele_countable, now on the additive space. -/
theorem tt_trace_second : SecondCountableTopology A := by
  letI : Countable (FinitePlace F) := finite_places_countable F
  letI : Countable W := (FinitePlace.equivHeightOneSpectrum (K:=F)).symm.injective.countable
  letI : ∀ w : W, ProperSpace (w.adicCompletion F) := fun w => completion_proper w
  letI : ∀ w : W, SecondCountableTopology (w.adicCompletion F) := fun _ => inferInstance
  letI : SecondCountableTopology (FiniteAdeleRing (𝓞 F) F) :=
    restricted_countable (R := fun w : W => w.adicCompletion F)
      (fun _ => Valued.valuationSubring_isOpen _)
  letI : ∀ j : InfinitePlace F, SecondCountableTopology j.Completion := fun j =>
    (InfinitePlace.Completion.isometryEquivRealOfIsReal
      (IsTotallyReal.isReal j)).isometry.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology A := by
    unfold AdeleRing InfiniteAdeleRing
    infer_instance
  exact inferInstance

theorem tt_trace_measure (ν : Measure Af) [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    [(ttRadialAdditive ν).IsAddLeftInvariant] {s : Set A}
    (vol : ((ttRadialAdditive ν).restrict s).real Set.univ = 1) :
    (ttRadialAdditive ν).IsAddHaarMeasure ∧ (ttRadialAdditive ν).Regular := by
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing FiniteAdeleRing
    infer_instance
  letI := adelic_local F
  letI := tt_trace_second (F:=F)
  let r : A → Af × (V → ℝ) := fun x => (x.2, upperProj x)
  have hr : Continuous r := continuous_snd.prodMk upper_proj_continuous
  have he (p : Af × (V → ℝ)) : r (ttRadialChart p) = p := by
    refine Prod.ext rfl (funext fun j => ?_)
    exact (archCoord j).apply_symm_apply _
  letI : IsFiniteMeasureOnCompacts (ttRadialAdditive ν) := by
    constructor
    intro K hk
    rw [ttRadialAdditive,Measure.map_apply tt_radial_chart_measurable hk.measurableSet]
    exact (measure_mono (show ttRadialChart ⁻¹' K ⊆ r '' K from
      fun p hp => ⟨_,hp,he p⟩)).trans_lt (hk.image hr).measure_lt_top
  letI : NeZero (ttRadialAdditive ν) := ⟨by
    intro h
    have hv := volume_one_iff.mp vol
    simp [h] at hv⟩
  letI : (ttRadialAdditive ν).Regular := by infer_instance
  exact ⟨{ toIsFiniteMeasureOnCompacts := inferInstance
           toIsAddLeftInvariant := inferInstance
           toIsOpenPosMeasure := inferInstance },inferInstance⟩

theorem tt_trace_poisson
    (ν : Measure Af) [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    [(ttRadialAdditive ν).IsAddLeftInvariant] {s : Set A}
    (hs : IsAddFundamentalDomain F s (ttRadialAdditive ν))
    (vol : ((ttRadialAdditive ν).restrict s).real Set.univ = 1)
    (sep : ∀ x : A, (∀ a : F, Ψ (ι a*x) = 1) → ∃ b : F, ι b = x)
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (ε : V → ℝ) (hε : ∀ j, |ε j| = 1) (f : Af → ℂ) (hf : Continuous f)
    (hfs : HasCompactSupport f)
    (hg : Continuous (ttRadialDual ν ttPeriodPhase f h))
    (hgs : HasCompactSupport (ttRadialDual ν ttPeriodPhase f h))
    (z : Aˣ) (scale : (ttRadialAdditive ν).map (fun x => x * (z⁻¹).val) =
      ENNReal.ofReal (mellinNorm z) • ttRadialAdditive ν) :
    (mellinNorm z : ℂ) * (∑' a : F, ttRadialTest true h ε
      (ttRadialDual ν ttPeriodPhase f h) (ι a * z.val)) =
        ∑' a : F, ttRadialTest false h ε f (ι a * (z⁻¹).val) := by
  obtain ⟨hμ,hr⟩ := tt_trace_measure ν vol
  exact tt_period_poisson ν hs vol (tt_trace_unique hs vol sep) h hh ε hε f hf hfs hg hgs z scale

end QuadraticTwists.Hilbert.Hecke
