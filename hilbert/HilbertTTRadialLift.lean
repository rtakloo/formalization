import HilbertTTRadialLattice
import HilbertMixedMellinBands

/-!
# §26, TeX lines 5919–5946. Radial dilation and a common fractional lattice

Takloo-Bighash's norm-one representatives are taken from a compact lift
of the norm-one class group. Compactness is the same global input as for
mixed_class_compact_lift in §25. No measurable selection is used.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum WithZeroMulInt Finset Oscillation
open NumberField.RingOfIntegers.HeightOneSpectrum MeasureTheory
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "V" => InfinitePlace F
local notation "d" => Fintype.card (InfinitePlace F)

theorem tt_radial_clear {K : Set Af} (hk : IsCompact K) :
    ∃ b : 𝓞 F, b ≠ 0 ∧ ∀ z ∈ K, algebraMap F Af (b:F) * z ∈ integralAdeles F := by
  let U := fun b : {b : 𝓞 F // b ≠ 0} =>
    {z : Af | algebraMap F Af (b.val : F) * z ∈ integralAdeles F}
  obtain ⟨S,hS⟩ := hk.elim_finite_subcover U
    (fun _ => (integral_open F).preimage (continuous_const.mul continuous_id)) (by
      intro z _
      obtain ⟨b,hb,he⟩ := clear_finite F z
      exact Set.mem_iUnion.mpr ⟨⟨b,hb⟩,he⟩)
  refine ⟨∏ b ∈ S, b.val,prod_ne_zero_iff.mpr (fun i _ => i.property),?_⟩
  intro z hz v
  obtain ⟨b,hb,he⟩ := Set.mem_iUnion₂.mp (hS hz)
  rw [← prod_erase_mul _ _ hb]
  let a := ∏ t ∈ S.erase b, t.val
  change (algebraMap F Af ((↑(a * b.val : 𝓞 F)) : F) * z) v ∈ _
  rw [show ((↑(a * b.val : 𝓞 F)) : F) = (a:F) * (b.val:F) from rfl,map_mul,mul_assoc]
  exact mul_mem (coe_mem_adicCompletionIntegers v a) (he v)

theorem tt_radial_support {K : Set Af} (hk : IsCompact K) :
    ∃ I : Ideal (𝓞 F), I ≠ 0 ∧ ∀ x : F, algebraMap F Af x ∈ K → x ∈ (1:J)/(I:J) := by
  obtain ⟨b,hb,he⟩ := tt_radial_clear hk
  let I := Ideal.span ({b} : Set (𝓞 F))
  have hi : I ≠ 0 := by simpa [I,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot] using hb
  refine ⟨I,hi,?_⟩
  intro x hx
  apply (FractionalIdeal.mem_div_iff_of_nonzero (FractionalIdeal.coeIdeal_ne_zero.mpr hi)).mpr
  intro y hy
  obtain ⟨a,ha,rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp ha
  apply (FractionalIdeal.mem_one_iff _).mpr
  apply mem_integers_of_valuation_le_one F
  intro v
  have ht := he _ hx
  rw [← map_mul] at ht
  have h1 : algebraMap F Af (x * algebraMap (𝓞 F) F (b*c)) ∈ integralAdeles F := by
    rw [map_mul (algebraMap (𝓞 F) F), show x * (algebraMap (𝓞 F) F b * algebraMap (𝓞 F) F c) =
      algebraMap (𝓞 F) F c * ((b:F) * x) by change x * ((b:F)*(c:F)) = (c:F)*((b:F)*x); ring,
      map_mul]
    exact fun w => mul_mem (coe_mem_adicCompletionIntegers w c) (ht w)
  have h2 := (completion_le v _).mpr (h1 v)
  change ‖FinitePlace.embedding v _‖ ≤ 1 at h2
  rw [FinitePlace.norm_def',NNReal.coe_le_one,toNNReal_le_one_iff (one_lt_absNorm_nnreal v)] at h2
  exact h2

theorem tt_radial_coefficients {K : Set Aˣ} (hk : IsCompact K)
    (f : Af → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ (I : Ideal (𝓞 F)) (B : ℝ), I ≠ 0 ∧ 0 ≤ B ∧
      ∀ y ∈ K, ∀ x : Fˣ, let a := f (algebraMap F Af (x:F) * y.val.2)
      ‖a‖ ≤ B ∧ (a ≠ 0 → (x:F) ∈ (1:J)/(I:J)) := by
  have ht : IsCompact (tsupport f) := hs
  obtain ⟨B,hB⟩ := ht.exists_bound_of_continuousOn hf.continuousOn
  let g := fun p : Af × Aˣ => p.1 * (p.2⁻¹).val.2
  have hg : Continuous g := continuous_fst.mul
    (continuous_snd.comp (Units.continuous_val.comp continuous_snd.inv))
  obtain ⟨I,hi,he⟩ := tt_radial_support ((ht.prod hk).image hg)
  refine ⟨I,max B 0,hi,le_max_right _ _,?_⟩
  intro y hy x a
  by_cases ha : a = 0
  · simp [ha]
  have hz : algebraMap F Af (x:F) * y.val.2 ∈ tsupport f := subset_tsupport f ha
  refine ⟨(hB _ hz).trans (le_max_left _ _),fun _ => he _ ?_⟩
  refine ⟨(_,y),⟨hz,hy⟩,?_⟩
  change algebraMap F Af (x:F) * y.val.2 * (y⁻¹).val.2 = _
  rw [mul_assoc,show y.val.2 * (y⁻¹).val.2 = (1:Af) from congrArg Prod.snd y.val_inv,mul_one]

variable [IsTotallyReal F]

theorem tt_radial_scales {K : Set Aˣ} (hk : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, ∀ j : V, δ ≤ |realAxisCoord j y.val| := by
  let g := fun y : Aˣ => fun j : V => (realAxisCoord j y.val)⁻¹
  have hg : Continuous g := continuous_pi fun j =>
    (((continuous_apply j).comp upper_proj_continuous).comp Units.continuous_val).inv₀
      (fun y => (mellinRealUnit j y).ne_zero)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨(max B 1)⁻¹,by positivity,?_⟩
  intro y hy j
  have he := (norm_le_pi_norm (g y) j).trans ((hB y hy).trans (le_max_left B 1))
  rw [Real.norm_eq_abs] at he
  change |(realAxisCoord j y.val)⁻¹| ≤ _ at he
  rw [abs_inv] at he
  exact (inv_anti₀ (inv_pos.mpr (abs_pos.mpr (mellinRealUnit j y).ne_zero)) he).trans_eq
    (inv_inv _)

def ttRadialScalar (q : ℝˣ) : Aˣ :=
  let z : ℝˣ → A := fun u => ((fun j => (archCoord j).symm u.val), (1:Af))
  have hz (u : ℝˣ) : z u * z u⁻¹ = 1 := by
    refine Prod.ext (funext fun j => ?_) (one_mul _)
    change (archCoord j).symm u.val * (archCoord j).symm (u⁻¹).val = 1
    rw [← map_mul,← Units.val_mul,mul_inv_cancel,Units.val_one,map_one]
  ⟨z q,z q⁻¹,hz q,by rw [mul_comm,hz]⟩

theorem tt_radial_scalar_real (q : ℝˣ) (j : V) :
    realAxisCoord j (ttRadialScalar q).val = q.val :=
  (archCoord j).apply_symm_apply _

theorem tt_radial_scalar_inv (q : ℝˣ) :
    (ttRadialScalar (F:=F) q)⁻¹ = ttRadialScalar q⁻¹ := Units.ext rfl

def ttRadialRoot (r : ℝ) (hr : 0 < r) : ℝˣ :=
  Units.mk0 (r ^ (1/(d:ℝ))) (by positivity)

theorem tt_radial_scalar_norm (r : ℝ) (hr : 0 < r) :
    mellinNorm (F:=F) (ttRadialScalar (ttRadialRoot (F:=F) r hr)) = r := by
  let q := ttRadialRoot (F:=F) r hr
  have hf (w : FinitePlace F) : ‖finiteAxisCoord w (ttRadialScalar q).val‖ = 1 := by
    change ‖(1 : fieldAt w)‖ = 1
    exact norm_one
  change mellinNorm (F:=F) (ttRadialScalar q) = r
  simp only [mellinNorm,hf,finprod_one,mul_one,tt_radial_scalar_real,prod_const,card_univ]
  change ‖r ^ (1/(d:ℝ))‖ ^ d = r
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=V)).ne'
  rw [Real.norm_of_nonneg (by positivity),← Real.rpow_mul_natCast hr.le,
    one_div_mul_cancel hd,Real.rpow_one]

/-- The function on the adèles, with the real constants already included
in its finite coefficient. The sign ε allows reflection. -/
def ttRadialTest (dual : Bool) (h : V → ℕ) (ε : V → ℝ) (f : Af → ℂ) (y : A) : ℂ :=
  f y.2 * ∏ j, ttRadialAxis dual (h j) (ε j * realAxisCoord j y)

def ttRadialSeries (φ : A → ℂ) (y : Aˣ) : ℂ :=
  ∑' x : Fˣ, φ (algebraMap F A (x:F) * y.val)

theorem tt_radial_series_sample (dual : Bool) (h : V → ℕ) (ε : V → ℝ)
    (f : Af → ℂ) (q : ℝˣ) (y : Aˣ) :
    ttRadialSeries (ttRadialTest dual h ε f) (ttRadialScalar q * y) =
      ∑' x, ttRadialSample dual h q.val (fun j => ε j * realAxisCoord j y.val)
        (fun x => f (algebraMap F Af (x:F) * y.val.2)) x := by
  unfold ttRadialSeries
  refine tsum_congr fun x => ?_
  unfold ttRadialTest ttRadialSample
  congr 1
  · change f (algebraMap F Af (x:F) * (1 * y.val.2)) = _
    rw [one_mul]
  refine prod_congr rfl fun j _ => ?_
  have he : realAxisCoord j (algebraMap F A (x:F)) = arch IsTotallyReal.isReal (x:F) j :=
    InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal j) (x:F)
  rw [Units.val_mul,map_mul,map_mul,he,tt_radial_scalar_real]
  congr 1
  ring

omit [IsTotallyReal F] in
theorem tt_radial_series_invariant (φ : A → ℂ) {x y : Aˣ}
    (he : (x : mellinClass F) = (y : mellinClass F)) :
    ttRadialSeries φ x = ttRadialSeries φ y := by
  obtain ⟨a,ha⟩ := QuotientGroup.eq.mp he
  let u := Units.map (algebraMap F A).toMonoidHom a
  have eq : y = u*x := by rw [show u = x⁻¹*y from ha,mul_comm,mul_inv_cancel_left]
  rw [eq]
  unfold ttRadialSeries
  have h := (Equiv.mulRight a).tsum_eq (fun b : Fˣ => φ (algebraMap F A (b:F) * x.val))
  rw [← h]
  refine tsum_congr fun b => ?_
  change φ (algebraMap F A ((b:F)*(a:F)) * x.val) =
    φ (algebraMap F A (b:F) * (algebraMap F A (a:F) * x.val))
  rw [map_mul,mul_assoc]

/-- The split between the rational zero and nonzero terms is justified
at every idèle, on both sides of the Poisson formula. -/
theorem tt_radial_full_sum (dual : Bool) (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (ε : V → ℝ) (hε : ∀ j, |ε j| = 1) (f : Af → ℂ) (hf : Continuous f)
    (hs : HasCompactSupport f) (y : Aˣ) :
    let φ := ttRadialTest dual h ε f
    Summable (fun x : F => φ (algebraMap F A x * y.val)) ∧
    (∑' x : F, φ (algebraMap F A x * y.val)) = φ 0 + ttRadialSeries φ y := by
  intro φ
  obtain ⟨I,B,hi,hb,hf'⟩ := tt_radial_coefficients (isCompact_singleton (x:=y)) f hf hs
  obtain ⟨δ,hδ,hd⟩ := tt_radial_scales (isCompact_singleton (x:=y))
  let u := fun j => ε j * realAxisCoord j y.val
  let a := fun x : Fˣ => f (algebraMap F Af (x:F) * y.val.2)
  have hu (j) : δ ≤ |u j| := by simp only [u,abs_mul,hε,one_mul]; exact hd y rfl j
  have ha (x) : ‖a x‖ ≤ B := (hf' y rfl x).1
  let g := fun b : Bool => ttRadialSample b h 1 u a
  have hg (b x) (hx : g b x ≠ 0) : (x:F) ∈ (1:J)/(I:J) :=
    (hf' y rfl x).2 (fun e => hx (by change a x = 0 at e; simp [g,ttRadialSample,e]))
  have hm := tt_radial_sample_bound (R:=1) hδ zero_le_one hb h hh u hu a ha
  have ht : Summable (fun x => ‖g dual x‖) := by
    cases dual
    · exact (tt_radial_lattice_sum I hi (C:=B * (2+2/δ^2)^d) (by positivity) le_rfl le_rfl
        _ (hg false) (fun x => (hm x).1)).1
    · obtain ⟨_,_,hl⟩ := tt_radial_large I hi
        (C:=B * ∏ j, ((h j - 1).factorial : ℝ)) (by positivity) hδ 0
      exact (hl 1 le_rfl _ (hg true) (fun x => by rw [Real.one_rpow]; exact (hm x).2)).1
  let p := fun x : F => φ (algebraMap F A x * y.val)
  have he : Summable (fun x : Fˣ => p (x:F)) := by
    refine ht.of_norm.congr fun x => ?_
    have h1 (j : V) : realAxisCoord j (algebraMap F A (x:F)) =
        arch IsTotallyReal.isReal (x:F) j :=
      InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal j) (x:F)
    unfold p φ ttRadialTest g ttRadialSample
    congr 1
    exact prod_congr rfl fun j _ => by rw [map_mul,h1,one_mul]; unfold u; congr 1; ring
  have hv : Summable (fun x : {x : F // x ≠ 0} => p x.val) :=
    (unitsEquivNeZero.summable_iff).mp he
  have h0 : Summable (fun x : F => if x = 0 then p 0 else 0) :=
    summable_of_ne_finset_zero (s:={0}) fun x hx => if_neg (by simpa using hx)
  have hall : Summable p := by
    refine (h0.add (summable_subtype_iff_indicator (s:={x : F | x ≠ 0}) (f:=p) |>.mp hv)).congr
      (fun x => ?_)
    by_cases hx : x = 0 <;> simp [Set.indicator,hx]
  refine ⟨hall,?_⟩
  change (∑' x, p x) = φ 0 + ∑' x : Fˣ, p (x:F)
  rw [hall.tsum_eq_add_tsum_ite 0,show p 0 = φ 0 by simp [p]]
  congr 1
  refine Eq.trans ?_ (unitsEquivNeZero.tsum_eq (fun x : {x : F // x ≠ 0} => p x.val)).symm
  refine Eq.trans ?_ (_root_.tsum_subtype {x : F | x ≠ 0} p).symm
  exact tsum_congr fun x => by by_cases hx : x = 0 <;> simp [Set.indicator,hx]

theorem tt_radial_transform_zero (h : V → ℕ) (ε : V → ℝ) (f : Af → ℂ) :
    ttRadialTest true h ε f 0 = 0 := by
  unfold ttRadialTest
  rw [prod_eq_zero (mem_univ (Classical.arbitrary V)) (by simp [ttRadialAxis]),mul_zero]

attribute [local instance] mixedIdeleMeas mixedIdeleBorel

def ttRadialFibre (h : V → ℕ) (ε : V → ℝ) (f : Af → ℂ) (p : ℝ × Aˣ) : ℂ :=
  (p.1 : ℂ) * ∑' x, ttRadialSample true h (p.1 ^ (1/(d:ℝ)))
    (fun j => ε j * realAxisCoord j p.2.val)
    (fun x => f (algebraMap F Af (x:F) * p.2.val.2)) x

theorem tt_radial_fibre_eq (h : V → ℕ) (ε : V → ℝ) (f : Af → ℂ)
    (r : ℝ) (hr : 0 < r) (y : Aˣ) :
    ttRadialFibre h ε f (r,y) = (r : ℂ) * ttRadialSeries (ttRadialTest true h ε f)
      (ttRadialScalar (ttRadialRoot (F:=F) r hr) * y) := by
  rw [tt_radial_series_sample]
  rfl

theorem tt_radial_fibre_measurable [Countable F] (h : V → ℕ) (ε : V → ℝ)
    (f : Af → ℂ) (hf : Continuous f) : Measurable (ttRadialFibre h ε f) := by
  letI : Countable Fˣ := Function.Injective.countable (f:=fun x : Fˣ => (x:F)) Units.ext
  have hy : Measurable (fun p : ℝ × Aˣ => p.2) := measurable_snd
  have hx : Measurable (fun p : ℝ × Aˣ => p.1) := measurable_fst
  unfold ttRadialFibre
  refine Measurable.mul (by fun_prop) (tsum_meas _ ?_)
  intro x
  unfold ttRadialSample
  have hF : Continuous (fun y : Aˣ => f (algebraMap F Af (x:F) * y.val.2)) :=
    hf.comp (continuous_const.mul (continuous_snd.comp Units.continuous_val))
  refine (hF.measurable.comp hy).mul (Finset.measurable_prod _ fun j _ => ?_)
  have hc : Continuous (fun y : Aˣ => realAxisCoord j y.val) :=
    ((continuous_apply j).comp upper_proj_continuous).comp Units.continuous_val
  have hm : Measurable (ttRadialAxis true (h j)) := by
    unfold ttRadialAxis
    simp only [if_true]
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    fun_prop
  exact hm.comp ((measurable_const.mul (hc.measurable.comp hy)).mul
    ((hx.pow_const _).mul measurable_const))

/-- The radial theorem for any finite measure supported on norm-one
idèles. It applies to the Haar measure on norm-one classes transported
to representatives. The power estimates are independent of the lifts.
The Poisson input is restricted to norms at most one. -/
theorem tt_radial_lift_tails [Countable F]
    (compact : IsCompact {y : mellinClass F | mellinClassNorm (F:=F) y = 1})
    (μ : Measure Aˣ) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ, mellinNorm y = 1)
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (ε : V → ℝ) (hε : ∀ j, |ε j| = 1)
    (f g : Af → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g)
    (poisson : ∀ z : Aˣ, mellinNorm z ≤ 1 →
      (mellinNorm z : ℂ) * (∑' x : F, ttRadialTest true h ε g (algebraMap F A x * z.val)) =
        ∑' x : F, ttRadialTest false h ε f (algebraMap F A x * (z⁻¹).val))
    (n : ℕ) :
    ttRadialTails (fun r => ∫ y, ttRadialFibre h ε g (r,y) ∂μ)
      (μ.real Set.univ • ttRadialTest false h ε f 0) ((n:ℝ)+1) (2/(d:ℝ)) := by
  obtain ⟨K,hk,cover⟩ := mixed_class_compact_lift compact
  let T := K ∪ Inv.inv '' K
  have ht : IsCompact T := hk.union (hk.image continuous_inv)
  obtain ⟨δ,hδ,hd⟩ := tt_radial_scales ht
  obtain ⟨I,B,hi,hb,hf'⟩ := tt_radial_coefficients ht f hf hfs
  obtain ⟨D,C,hD,hc,hg'⟩ := tt_radial_coefficients ht g hg hgs
  have hs (y : Aˣ) (hy : y ∈ T) (j : V) : δ ≤ |ε j * realAxisCoord j y.val| := by
    rw [abs_mul,hε,one_mul]
    exact hd y hy j
  have lift (r : ℝ) (hr : 0 < r) (y : Aˣ) (hy : mellinNorm y = 1) :
      ∃ w ∈ K, mellinNorm w = 1 ∧ ttRadialFibre h ε g (r,y) =
        (r:ℂ) * ttRadialSeries (ttRadialTest true h ε g)
          (ttRadialScalar (ttRadialRoot (F:=F) r hr) * w) := by
    obtain ⟨w,hw,he⟩ := cover (show (y : mellinClass F) ∈ _ from hy)
    have hn : mellinNorm w = 1 := (congrArg (mellinClassNorm (F:=F)) he).trans hy
    refine ⟨w,hw,hn,?_⟩
    rw [tt_radial_fibre_eq h ε g r hr]
    congr 1
    apply tt_radial_series_invariant
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul]
    exact congrArg (_ * ·) he.symm
  refine tt_radial_profile_tails μ _ (tt_radial_fibre_measurable h ε g hg) _ I D hi hD
    h hh hδ (le_max_of_le_left hb : 0 ≤ max B C) ?_ ?_ n
  · intro r hr hr1
    filter_upwards [hμ] with y hy
    obtain ⟨w,hw,hn,he⟩ := lift r hr y hy
    have hwi : w⁻¹ ∈ T := Or.inr ⟨w,hw,rfl⟩
    have hm : mellinNorm (ttRadialScalar (ttRadialRoot (F:=F) r hr) * w) = r := by
      rw [mellinNorm_mul,tt_radial_scalar_norm,hn,mul_one]
    have hp := poisson _ (hm.le.trans hr1)
    rw [(tt_radial_full_sum true h hh ε hε g hg hgs _).2,
      (tt_radial_full_sum false h hh ε hε f hf hfs _).2,tt_radial_transform_zero,zero_add,
      hm,mul_inv,tt_radial_scalar_inv,tt_radial_series_sample false] at hp
    refine ⟨_,_,hs _ hwi,fun x => (hf' _ hwi x).1.trans (le_max_left B C),
      fun x => (hf' _ hwi x).2,?_⟩
    exact he.trans hp
  · intro r hr
    filter_upwards [hμ] with y hy
    obtain ⟨w,hw,_,he⟩ := lift r (zero_lt_one.trans_le hr) y hy
    have hw' : w ∈ T := Or.inl hw
    rw [tt_radial_series_sample] at he
    exact ⟨_,_,hs _ hw',fun x => (hg' _ hw' x).1.trans (le_max_right B C),
      fun x => (hg' _ hw' x).2,he⟩

end QuadraticTwists.Hilbert.Hecke
