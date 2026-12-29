import HilbertTTRadialDilation
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-! §26, v1 lines 5909–5918. Compactness of norm-one idèle classes.
Use additive Blichfeldt reduction twice, in opposite directions. The
product of the two resulting nonzero rational numbers lies in a fixed
compact set, so only finitely many corrections are needed to control
the inverse coordinate of the idèle. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Oscillation Filter Topology
open scoped Classical ENNReal Pointwise
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "V" => InfinitePlace F
local notation "ι" => algebraMap F A
local notation "q" => (fun y : U => (y : mellinClass F))
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  ttAfMeas ttAfBorel

theorem tt_compact_diagonal {K : Set A} (hk : IsCompact K) :
    {a : Fˣ | ι (a:F) ∈ K}.Finite := by
  obtain ⟨I,hI,hs⟩ := tt_radial_support (hk.image continuous_snd)
  let f := fun a : Fˣ => if ι (a:F) ∈ K then (1:ℂ) else 0
  let g := fun y : A => (∏ j, (1 + |realAxisCoord j y|))^2
  have hg : Continuous g := by
    change Continuous (fun y : A => (∏ j, (1 + |upperProj y j|))^2)
    exact (continuous_finset_prod _ fun j _ => continuous_const.add
      ((continuous_apply j).comp upper_proj_continuous).abs).pow _
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  have hi : Summable (fun a => ‖f a‖) := by
    refine (tt_radial_lattice_sum I hI (le_max_right B 0) (R:=1) le_rfl (N:=2) le_rfl f ?_ ?_).1
    · intro a ha
      have hv : ι (a:F) ∈ K := by by_contra hn; simp [f,hn] at ha
      exact hs _ ⟨_,hv,rfl⟩
    intro a
    by_cases ha : ι (a:F) ∈ K
    · have he (j : V) : realAxisCoord j (ι (a:F)) = arch IsTotallyReal.isReal (a:F) j :=
        InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal j) (a:F)
      have hb := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
        ((hB _ ha).trans (le_max_left B 0)))
      simpa only [f,if_pos ha,norm_one,one_mul,ttRadialHeight,g,he] using hb
    simp [f,ha]
  have ht : ∀ᶠ a in cofinite, ‖f a‖ < 1 :=
    hi.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
  exact (show {a | ‖f a‖ < 1}ᶜ.Finite from ht).subset (fun a ha => by
    change ι (a:F) ∈ K at ha
    simp [f,ha])

variable [Countable F]

theorem tt_large_additive_box (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Countable F] :
    ∃ K : Set (AdeleRing (𝓞 F) F), IsCompact K ∧
      ∀ y : (AdeleRing (𝓞 F) F)ˣ, mellinNorm y = 1 →
        ∃ a : Fˣ, algebraMap F (AdeleRing (𝓞 F) F) (a:F) * y.val ∈ K := by
  letI : T2Space (AdeleRing (𝓞 F) F) := by
    unfold AdeleRing InfiniteAdeleRing FiniteAdeleRing
    infer_instance
  obtain ⟨ν,hν,hσ,hcal⟩ := tt_trace_finite_exists F
  letI := ttTraceFiniteLocal (F:=F)
  let μ := ttRadialAdditive ν
  letI := tt_trace_chart_haar ν
  have hs := trace_domain_fundamental μ
  have hv := tt_trace_chart_mass ν hcal hs
  obtain ⟨_,hr⟩ := tt_trace_measure ν hv
  have h1 := volume_one_iff.mp hv
  let t := ttRadialScalar (F:=F) (ttRadialRoot (F:=F) 2 (by norm_num))
  have h2 : mellinNorm t = 2 := tt_radial_scalar_norm _ _
  have hbig : 1 < μ Set.univ := by
    have hm := tt_adelic_dilation t μ
    rw [h2] at hm
    have hu : μ Set.univ = ENNReal.ofReal 2 * μ Set.univ := by
      simpa [Measure.map_apply (show Measurable (fun x => x * (t⁻¹).val) from
        (continuous_id.mul continuous_const).measurable)] using congrArg (fun ξ => ξ Set.univ) hm
    rw [hu]
    exact lt_of_lt_of_le (by norm_num : (1:ℝ≥0∞) < ENNReal.ofReal 2 * 1)
      (mul_le_mul_of_nonneg_left (h1.ge.trans (measure_mono (Set.subset_univ _))) (zero_le _))
  obtain ⟨B,_,hb,hμ⟩ := isOpen_univ.exists_lt_isCompact hbig
  refine ⟨_,(hb.prod hb).image (continuous_fst.sub continuous_snd),?_⟩
  intro y hy
  let f := fun x => x * y.val
  have hf : Measurable f := (continuous_id.mul continuous_const).measurable
  have hinv : mellinNorm y⁻¹ = 1 := by
    have h := mellinNorm_mul y y⁻¹
    rw [hy,one_mul,mul_inv_cancel] at h
    exact h.symm.trans (by simpa using mellinNorm_rational (1:Fˣ))
  have he := tt_adelic_dilation y⁻¹ μ
  rw [inv_inv,hinv,ENNReal.ofReal_one,one_smul] at he
  have hm : μ (f ⁻¹' B) = μ B := (Measure.map_apply hf hb.measurableSet).symm.trans
    (congrArg (fun ξ => ξ B) he)
  obtain ⟨a,b,hab,hdis⟩ := exists_pair_mem_lattice_not_disjoint_vadd hs
    (hb.measurableSet.preimage hf).nullMeasurableSet (by rw [hm]; exact h1.trans_lt hμ)
  obtain ⟨z,hz,hz'⟩ := Set.not_disjoint_iff.mp hdis
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨w,hw,hwx⟩ := hz'
  let r := algebraMap F (AdeleRing (𝓞 F) F)
  change r b + w = r a + x at hwx
  refine ⟨Units.mk0 (a-b) (sub_ne_zero.mpr hab),(f w,f x),⟨hw,hx⟩,?_⟩
  change w*y.val - x*y.val = r (a-b)*y.val
  rw [← sub_mul,map_sub]
  exact congrArg (· * y.val) (by linear_combination hwx)


theorem tt_norm_one_lift :
    ∃ K : Set U, IsCompact K ∧
      q '' K = {y : mellinClass F | mellinClassNorm (F:=F) y = 1} := by
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing FiniteAdeleRing
    infer_instance
  obtain ⟨B,hB,h⟩ := tt_large_additive_box F
  let S := {a : Fˣ | ι (a:F) ∈ B * B}
  have hs : S.Finite := tt_compact_diagonal (hB.mul hB)
  let R := (fun a : Fˣ => ι ((a⁻¹:Fˣ):F)) '' S
  have hr : IsCompact R := (hs.image _).isCompact
  let K := (fun x : U => (x.val,(x⁻¹).val)) ⁻¹' (B ×ˢ (R * B))
  have hk : IsCompact K :=
    (mixed_units_closed (M:=A)).isCompact_preimage (hB.prod (hr.mul hB))
  refine ⟨K ∩ {x : U | mellinNorm x = 1},hk.inter_right
    (isClosed_eq mixed_mellin_norm_continuous continuous_const),?_⟩
  ext z
  constructor
  · rintro ⟨x,⟨_,hx⟩,rfl⟩
    exact hx
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective z
  intro hy
  change mellinNorm y = 1 at hy
  have hinv : mellinNorm y⁻¹ = 1 := by
    have h' := mellinNorm_mul y y⁻¹
    rw [hy,one_mul,mul_inv_cancel] at h'
    exact h'.symm.trans (by simpa using mellinNorm_rational (1:Fˣ))
  obtain ⟨a,ha⟩ := h y hy
  obtain ⟨b,hb⟩ := h y⁻¹ hinv
  let r := Units.map (ι).toMonoidHom
  have hab : a*b ∈ S := by
    refine ⟨_,ha,_,hb,?_⟩
    change ι (a:F) * y.val * (ι (b:F) * (y⁻¹).val) = ι ((a*b:Fˣ):F)
    rw [Units.val_mul,map_mul,mul_mul_mul_comm,Units.mul_inv,mul_one]
  refine ⟨r a * y,⟨⟨ha,?_⟩,?_⟩,?_⟩
  · refine ⟨_,⟨a*b,hab,rfl⟩,_,hb,?_⟩
    change ((r ((a*b)⁻¹)) * (r b * y⁻¹)).val = ((r a * y)⁻¹).val
    rw [map_inv,map_mul,_root_.mul_inv_rev,_root_.mul_inv_rev]
    rw [mul_mul_mul_comm,inv_mul_cancel,one_mul,mul_comm]
  · change mellinNorm (r a * y) = 1
    rw [mellinNorm_mul,hy,mul_one]
    exact mellinNorm_rational a
  · apply QuotientGroup.eq.mpr
    refine ⟨a⁻¹,?_⟩
    change r a⁻¹ = (r a * y)⁻¹ * y
    rw [map_inv,_root_.mul_inv_rev]
    rw [mul_comm y⁻¹, mul_assoc,inv_mul_cancel,mul_one]

theorem tt_norm_one_compact :
    IsCompact {y : mellinClass F | mellinClassNorm (F:=F) y = 1} := by
  obtain ⟨K,hK,he⟩ := tt_norm_one_lift (F:=F)
  rw [← he]
  exact hK.image QuotientGroup.continuous_mk

end QuadraticTwists.Hilbert.Hecke
