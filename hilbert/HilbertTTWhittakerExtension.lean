import HilbertTTWhittakerPeriod
import HilbertWeylEnvelope
import HilbertMixedRadialShell
import HilbertRealRotation
import HilbertWhittakerBadAction

/-! §§24–25, v1 lines 5405–5444 and 5663–5767. Extend the idèle
coefficients by zero to the finite adèles. Use the unramified Satake
estimate for norm at least four and a summable envelope at the remaining
places. Inversion on the diagonal is left and right Weyl translation.
The normalizations are those of Wei, Yang and Zhao §3.1 as in v1. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Filter Topology Finset Multiplicative
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical ComplexConjugate
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel mixedTorusAction mixedTorusVAdd finiteGroupTop
  adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "Q" => HeightOneSpectrum (𝓞 F)

theorem tt_envelope_one {q : ℝ} (hq : 4 ≤ q) (n : ℕ) :
    newEnvelope q n ≤ 1 := by
  have he : 2 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num
    exact hq
  have hp : (0:ℝ) < Real.sqrt q := by linarith
  simp only [newEnvelope,Int.natCast_nonneg,if_true,Int.toNat_natCast,inv_pow,← div_eq_mul_inv,
    div_le_one (pow_pos hp n)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    nlinarith [Nat.cast_nonneg (α:=ℝ) n]

variable (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "v₀" => (Valued.v : Valuation K ℤₘ₀)

def ttSatakeCeiling : ℝ := if 4 ≤ q then 1 else ∑' i, newEnvelope q i

theorem tt_satake_bound (W : LocalPGL K → ℂ) (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1)
    (table : MixedSphericalTable w W α) (x : Kˣ) :
    let z := W (shiftAt w (x:K) x.ne_zero)
    (‖(x:K)‖ = 1 → z = 1) ∧ (z ≠ 0 → ‖(x:K)‖ ≤ 1) ∧ ‖z‖ ≤ ttSatakeCeiling w := by
  intro z
  obtain ⟨right,X,ng,ip,h,T,hq,hb,matchVal⟩ := table
  have value (i : ℤ) (hx : x ∈ ttLayer v₀ i) : z = T.a i := by
    obtain ⟨y,hy,u,hu⟩ := matchVal i
    unfold z
    rw [mixed_shift_same w W right i x y hx hy,hu,T.values,Nat.cast_zero,sub_zero]
  have hp : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have he (n : ℕ) : newEnvelope q n ≤ ttSatakeCeiling w := by
    unfold ttSatakeCeiling
    split
    · exact tt_envelope_one (by assumption) n
    exact (envelope_summable hp).le_tsum n fun i _ => by unfold newEnvelope; split <;> positivity
  constructor
  · intro hx
    have hv : x ∈ ttLayer v₀ (0:ℤ) := (tt_norm_val w _ 0).mp (by simpa using hx)
    rw [value _ hv,T.zero]
  obtain ⟨i,hi⟩ := tt_layer_cover v₀ x
  rw [value i hi]
  rcases lt_or_ge i 0 with hn|hn
  · rw [T.neg _ hn,norm_zero]
    exact ⟨fun h => False.elim (h rfl),(by simpa [newEnvelope] using (zero_le_one.trans
      (show 1 ≤ ttSatakeCeiling w by simpa [newEnvelope] using he 0)))⟩
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hn
  constructor
  · intro _
    rw [(tt_norm_val w _ n).mpr hi]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp.le (by simp)
  rw [← ww_unitary_trace α ha] at hb
  refine le_trans ?_ (he n)
  simpa only [hq,newEnvelope,Int.natCast_nonneg,if_true,Int.toNat_natCast] using
    mixed_unram_bound T rfl (by rw [hq]; exact hp) α (α:ℂ)⁻¹ ha
      (mul_inv_cancel₀ α.ne_zero) (by rw [hq]; exact hb) n

theorem tt_satake_cofinite (F : Type) [Field F] [NumberField F] :
    ∀ᶠ w : FinitePlace F in cofinite, ttSatakeCeiling w = 1 := by
  have hi : Function.Injective (fun w : FinitePlace F => w.maximalIdeal.asIdeal) :=
    fun _ _ h => FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext h)
  apply eventually_cofinite.mpr
  refine ((Ideal.finite_setOf_absNorm_le 4).preimage hi.injOn).subset ?_
  intro w hw
  by_contra h
  have hq : 4 ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    change ¬ Ideal.absNorm w.maximalIdeal.asIdeal ≤ 4 at h
    exact_mod_cast (le_of_not_ge h)
  exact hw (if_pos hq)


def ttFiniteExtension (g : ∀ w : P, (fieldAt w)ˣ → ℂ) (z : Af) : ℂ :=
  if hz : ∃ y : U, y.val.2 = z then ∏ᶠ w, g w (mellinFiniteUnit w hz.choose) else 0

theorem tt_extension_eval (g : ∀ w : P, (fieldAt w)ˣ → ℂ) (y : U) :
    ttFiniteExtension g y.val.2 = ∏ᶠ w, g w (mellinFiniteUnit w y) := by
  have h : ∃ a : U, a.val.2 = y.val.2 := ⟨y,rfl⟩
  rw [ttFiniteExtension,dif_pos h]
  apply finprod_congr
  intro w
  apply congrArg (g w)
  apply Units.ext
  exact congrArg (fun x : Af => x w.maximalIdeal) h.choose_spec

theorem tt_extension_box (g : ∀ w : P, (fieldAt w)ˣ → ℂ)
    (hunit : ∀ᶠ w in cofinite, ∀ x : (fieldAt w)ˣ, ‖x.val‖ = 1 → g w x = 1)
    (hlarge : ∀ᶠ w in cofinite, ∀ x : (fieldAt w)ˣ,
      ‖g w x‖ ≤ 1 ∧ (g w x ≠ 0 → ‖x.val‖ ≤ 1))
    (hlocal : ∀ w, ∃ C : ℝ, 1 ≤ C ∧ ∀ x : (fieldAt w)ˣ,
      ‖g w x‖ ≤ C ∧ (g w x ≠ 0 → ‖x.val‖ ≤ C)) :
    HasCompactSupport (ttFiniteExtension g) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖ttFiniteExtension g z‖ ≤ B := by
  choose C hC hc using hlocal
  let T := (eventually_cofinite.mp hlarge).toFinset
  have ht (w : P) (hw : w ∉ T) (x : (fieldAt w)ˣ) :
      ‖g w x‖ ≤ 1 ∧ (g w x ≠ 0 → ‖x.val‖ ≤ 1) := by
    by_contra he
    exact hw ((eventually_cofinite.mp hlarge).mem_toFinset.mpr (fun h => he (h x)))
  have hr (y : U) : ∃ S : Finset P, T ⊆ S ∧ (∀ w, g w (mellinFiniteUnit w y) ≠ 1 → w ∈ S) ∧
      ttFiniteExtension g y.val.2 = ∏ w ∈ S, g w (mellinFiniteUnit w y) := by
    have h : ∀ᶠ w in cofinite, g w (mellinFiniteUnit w y) = 1 := by
      filter_upwards [hunit,mellinFinite_norm y] with w hw hy
      exact hw _ hy
    refine ⟨T ∪ (eventually_cofinite.mp h).toFinset,subset_union_left,
      (fun _ hw => mem_union.mpr (.inr ((eventually_cofinite.mp h).mem_toFinset.mpr hw))),?_⟩
    rw [tt_extension_eval]
    exact finprod_eq_prod_of_mulSupport_subset _ (fun w hw => mem_union.mpr
      (.inr ((eventually_cofinite.mp h).mem_toFinset.mpr hw)))
  constructor
  · let e : P ≃ Q := FinitePlace.equivHeightOneSpectrum
    let O := fun v : Q => (v.adicCompletionIntegers F : Set (v.adicCompletion F))
    let B := fun v : Q => Metric.closedBall (0:v.adicCompletion F)
      (if e.symm v ∈ T then C (e.symm v) else 1)
    have hB (v : Q) : IsCompact (B v) := isCompact_closedBall _ _
    have hb (v : Q) (hv : v ∉ T.map e.toEmbedding) : B v ⊆ O v := by
      have h : e.symm v ∉ T := fun H => hv (mem_map.mpr ⟨e.symm v,H,e.apply_symm_apply _⟩)
      unfold B O
      rw [if_neg h,integral_ball]
    have H := restricted_box_compact O (T.map e.toEmbedding) B hB hb
    apply H.of_isClosed_subset isClosed_closure
    apply closure_minimal _ H.isClosed
    intro z hz
    change ttFiniteExtension g z ≠ 0 at hz
    by_cases h : ∃ y : U, y.val.2 = z
    · obtain ⟨y,rfl⟩ := h
      obtain ⟨S,_,hsup,hs⟩ := hr y
      rw [hs] at hz
      intro v
      obtain ⟨w,rfl⟩ := e.surjective v
      unfold B
      rw [Metric.mem_closedBall,dist_zero_right,e.symm_apply_apply]
      change ‖(mellinFiniteUnit w y).val‖ ≤ _
      have hp : g w (mellinFiniteUnit w y) ≠ 0 := by
        by_contra h0
        exact hz (prod_eq_zero (hsup w (h0.trans_ne zero_ne_one)) h0)
      split
      · exact (hc w _).2 hp
      exact (ht w (by assumption) _).2 hp
    exact False.elim (hz (dif_neg h))
  refine ⟨∏ w ∈ T, C w,prod_nonneg (fun w _ => zero_le_one.trans (hC w)),?_⟩
  intro z
  by_cases h : ∃ y : U, y.val.2 = z
  · obtain ⟨y,rfl⟩ := h
    obtain ⟨S,hS,_,hs⟩ := hr y
    rw [hs,norm_prod]
    let b := fun w => if w ∈ T then C w else 1
    have he : (∏ w ∈ T, C w) = ∏ w ∈ S, b w := by
      exact (prod_congr rfl fun w hw => (if_pos hw).symm).trans
        (prod_subset hS (fun _ _ hw => if_neg hw))
    rw [he]
    refine prod_le_prod (fun _ _ => norm_nonneg _) (fun w _ => ?_)
    unfold b
    split
    · exact (hc w _).1
    exact (ht w (by assumption) _).1
  rw [ttFiniteExtension,dif_neg h,norm_zero]
  exact prod_nonneg (fun w _ => zero_le_one.trans (hC w))

def ttWeylUnit (k : Type) [Field k] : (LocalMat k)ˣ :=
  detUnit ⟨mixed 0,by simp [mixed,Matrix.det_fin_two]⟩

def ttWeylClass (k : Type) [Field k] := localClass (ttWeylUnit k)

theorem tt_weyl_map {k k' : Type} [Field k] [Field k'] (φ : k →+* k') :
    mapUnits₂ φ (ttWeylUnit k) = ttWeylUnit k' := by
  apply Units.ext
  rw [mapUnits₂_val]
  change φ.mapMatrix (mixed 0) = mixed 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,mixed]

theorem tt_weyl_diagonal {k : Type} [Field k] (y : kˣ) :
    ttWeylClass k * localClass (mellinUnit y⁻¹) =
      localClass (mellinUnit y) * ttWeylClass k := by
  rw [ttWeylClass,← map_mul,← map_mul]
  refine (local_class_iff _ _).mpr ⟨y,?_⟩
  change y.val • (mixed 0 * !![(y⁻¹).val,0;0,1]) = !![y.val,0;0,1] * mixed 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mixed,Matrix.mul_apply,Fin.sum_univ_two]

theorem tt_weyl_integral : ttWeylClass K ∈ unitAt w := by
  refine ⟨ttWeylUnit K,⟨?_,?_⟩,rfl⟩
  · change ∀ i j, ‖(mixed (0:K)) i j‖ ≤ 1
    intro i j
    fin_cases i <;> fin_cases j <;> simp [mixed]
  change ‖(mixed (0:K)).det‖ = 1
  simp [mixed,Matrix.det_fin_two]

variable [IsTotallyReal F]

def ttWeylGlobal (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : TraceGroup F :=
  diagonalPGL F (ttWeylClass F)

theorem tt_weyl_finite (w : P) : (ttWeylGlobal F).1 w = ttWeylClass (fieldAt w) :=
  congrArg localClass (tt_weyl_map (finiteEmbedding w))

theorem tt_weyl_real (v : V) : (ttWeylGlobal F).2 v = ttWeylClass ℝ :=
  congrArg localClass (tt_weyl_map (realEmbedding v))

theorem tt_weyl_transport (x : U) :
    mellinPoint (F:=F) ((x⁻¹:U) : mellinClass F) =
      leftProjection (diagonalPGL F).range (mellinRepresentative x * ttWeylGlobal F) := by
  have he : ttWeylGlobal F * mellinRepresentative x⁻¹ =
      mellinRepresentative x * ttWeylGlobal F := by
    refine Prod.ext (Subtype.ext (funext fun w => ?_)) (funext fun v => ?_)
    · change (ttWeylGlobal F).1 w * localClass (mellinUnit (mellinFiniteUnit w x⁻¹)) =
        localClass (mellinUnit (mellinFiniteUnit w x)) * (ttWeylGlobal F).1 w
      rw [tt_weyl_finite,mellinFiniteUnit,map_inv]
      exact tt_weyl_diagonal _
    change pglMap (realEmbedding v) (ttWeylClass F) * localClass (mellinUnit (mellinRealUnit v x⁻¹)) =
      localClass (mellinUnit (mellinRealUnit v x)) * pglMap (realEmbedding v) (ttWeylClass F)
    have hw : pglMap (realEmbedding v) (ttWeylClass F) = ttWeylClass ℝ := congrArg localClass (tt_weyl_map (realEmbedding v))
    rw [hw,mellinRealUnit,map_inv]
    exact tt_weyl_diagonal _
  rw [← he]
  exact (leftProjection_smul (diagonalPGL F).range ⟨_,⟨ttWeylClass F,rfl⟩⟩
    (mellinRepresentative x⁻¹)).symm

variable (E : Finset (FinitePlace F)) (W : ∀ w : (FinitePlace F), LocalPGL (fieldAt w) → ℂ) (α : (FinitePlace F) → ℂˣ)

def ttShiftProfile (j : Bool) (w : P) (x : (fieldAt w)ˣ) :=
  if j then W w (shiftAt w x.val x.ne_zero * ttWeylClass (fieldAt w))
  else W w (shiftAt w x.val x.ne_zero)

omit [IsTotallyReal F] in
theorem tt_whittaker_extend (ha : ∀ w ∉ E, ‖(α w:ℂ)‖ = 1)
    (tables : ∀ w ∉ E, MixedSphericalTable w (W w) (α w)) (j : Bool)
    (bad : ∀ w ∈ E, ∃ C : ℝ, 1 ≤ C ∧ ∀ x : (fieldAt w)ˣ,
      ‖ttShiftProfile W j w x‖ ≤ C ∧ (ttShiftProfile W j w x ≠ 0 → ‖x.val‖ ≤ C)) :
    HasCompactSupport (ttFiniteExtension (ttShiftProfile W j)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖ttFiniteExtension (ttShiftProfile W j) z‖ ≤ B := by
  have good (w) (hw : w ∉ E) (x : (fieldAt w)ˣ) :
      ttShiftProfile W j w x = W w (shiftAt w x.val x.ne_zero) := by
    cases j
    · rfl
    exact (tables w hw).1 _ _ (tt_weyl_integral w)
  have he : ∀ᶠ w in cofinite, w ∉ E := E.finite_toSet.eventually_cofinite_nmem
  apply tt_extension_box
  · filter_upwards [he] with w hw
    intro x
    rw [good w hw]
    exact (tt_satake_bound w _ _ (ha w hw) (tables w hw) x).1
  · filter_upwards [he,tt_satake_cofinite F] with w hw h
    intro x
    rw [good w hw]
    have t := tt_satake_bound w _ _ (ha w hw) (tables w hw) x
    exact ⟨t.2.2.trans_eq h,t.2.1⟩
  intro w
  by_cases hw : w ∈ E
  · exact bad w hw
  refine ⟨max 1 (ttSatakeCeiling w),le_max_left _ _,?_⟩
  intro x
  rw [good w hw]
  have t := tt_satake_bound w _ _ (ha w hw) (tables w hw) x
  exact ⟨le_max_of_le_right t.2.2,fun hn => le_max_of_le_left (t.2.1 hn)⟩

section Exceptional
variable (D : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (i : D.D.Ω)
omit [IsTotallyReal F]

theorem tt_shell_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : Kˣ, ‖whittakerAt w D i (D.h i) x.val‖ ≤ C ∧
      (whittakerAt w D i (D.h i) x.val ≠ 0 → ‖x.val‖ ≤ C) := by
  refine ⟨max 1 ‖D.Δ‖,le_max_left _ _,?_⟩
  intro x
  rw [whittakerAt,D.H.vector,unitIndicator]
  by_cases h : D.Δ⁻¹ * x.val ∈ unitShell w
  · rw [Set.indicator_of_mem h,norm_one]
    change ‖D.Δ⁻¹ * x.val‖ = 1 at h
    rw [norm_mul,norm_inv,← div_eq_inv_mul,div_eq_one_iff_eq (norm_ne_zero_iff.mpr
      (show D.Δ ≠ 0 from delta_ne w (placeModel w D)))] at h
    exact ⟨le_max_left _ _,fun _ => le_max_of_le_right h.le⟩
  rw [Set.indicator_of_not_mem h,norm_zero]
  exact ⟨zero_le_one.trans (le_max_left _ _),fun h => False.elim (h rfl)⟩

theorem tt_kirillov_radial_bound (v : D.D.X i)
    (rad : ∀ x y : K, ‖x‖ = ‖y‖ → D.P.W i v x = D.P.W i v y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : K, z ≠ 0 → ‖D.P.W i v z‖ ≤ C := by
  let f := fun x => ‖conj (D.P.W i v x) * D.P.W i v x‖
  have hi : Integrable f D.P.ν := (D.P.product i v v).norm
  refine ⟨max 1 (∫ x, f x ∂D.P.ν),le_max_left _ _,?_⟩
  intro z hz
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (show z ∈ ⋃ k, mixedRadialShell w k by
    rw [(mixed_radial_shells w).2.2]; exact hz)
  have hm := mixed_radial_mass w D.P.ν D.H.inv (mixed_excluded_mass w D) k
  have he : (∫ x in mixedRadialShell w k, f x ∂D.P.ν) = ‖D.P.W i v z‖^2 := by
    have ee : Set.EqOn f (fun _ => ‖D.P.W i v z‖^2) (mixedRadialShell w k) := by
      intro x hx
      have ex : ‖x‖ = ‖z‖ := (show ‖x‖ = q^k from hx).trans (Eq.symm hk)
      simp [f,rad _ _ ex,norm_mul,sq]
    rw [setIntegral_congr_fun ((mixed_radial_shells w).1 k) ee,setIntegral_const,measureReal_def,hm]
    simp
  have hle := setIntegral_le_integral (s:=mixedRadialShell w k) hi
    (Eventually.of_forall fun _ => norm_nonneg _)
  rw [he] at hle
  rcases le_total ‖D.P.W i v z‖ 1 with h|h
  · exact le_max_of_le_left h
  exact le_max_of_le_right (by nlinarith)

/- Use the almost-everywhere unipotent action, simultaneously on a
countable dense subgroup, at one point of each positive-mass shell.
The normalization is that of Michel–Venkatesh (3.8) and Schmidt (48)
as in HilbertKirillovAverages. -/
theorem tt_kirillov_smooth_bound [Countable F] (v : D.D.X i)
    (rad : ∀ x y : K, ‖x‖ = ‖y‖ → D.P.W i v x = D.P.W i v y)
    (smooth : ∀ᶠ b in 𝓝 (0:K), D.D.ρ i (D.P.N b) v = v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : Kˣ, ‖whittakerAt w D i v x.val‖ ≤ C ∧
      (whittakerAt w D i v x.val ≠ 0 → ‖x.val‖ ≤ C) := by
  obtain ⟨B,hB,hb⟩ := tt_kirillov_radial_bound w D i v rad
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp smooth
  obtain ⟨c,_,hc⟩ := (mixed_trace_exact w).witness
  have hd : D.Δ ≠ 0 := delta_ne w (placeModel w D)
  refine ⟨max B (‖c‖/r),le_max_of_le_left hB,?_⟩
  intro x
  let z := D.Δ⁻¹ * x.val
  have hz : z ≠ 0 := mul_ne_zero (inv_ne_zero hd) x.ne_zero
  refine ⟨le_max_of_le_left (hb _ hz),fun hn => le_max_of_le_right ?_⟩
  by_contra! h
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (show z ∈ ⋃ k, mixedRadialShell w k by
    rw [(mixed_radial_shells w).2.2]; exact hz)
  have hm := mixed_radial_mass w D.P.ν D.H.inv (mixed_excluded_mass w D) k
  have ha := ae_all_iff.mpr (fun t : F => D.P.action i (finiteEmbedding w t) v)
  obtain ⟨y,hy,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (hm.trans_ne one_ne_zero) (ae_restrict_of_ae ha)
  have ey : ‖y‖ = ‖z‖ := (show ‖y‖ = q^k from hy).trans (Eq.symm hk)
  have hy' : D.P.W i v y ≠ 0 := (rad y z ey).trans_ne hn
  have eq : ‖D.Δ * y‖ = ‖x.val‖ := by
    rw [norm_mul,ey,← norm_mul,show D.Δ * z = _ from mul_inv_cancel_left₀ hd x.val]
  have hd' := norm_ne_zero_iff.mp (eq.trans_ne (norm_ne_zero_iff.mpr x.ne_zero))
  let T := {b : K | ‖b‖ < r ∧ mixedTraceChar w (D.Δ * y * b) ≠ 1}
  have ht : IsOpen T := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_ne_fun ((conductor_character w (mixed_trace_exact w)).1.comp
      (continuous_const.mul continuous_id)) continuous_const)
  have hm' : c / (D.Δ*y) ∈ T := by
    constructor
    · rw [norm_div,eq,div_lt_iff₀ (norm_pos_iff.mpr x.ne_zero),mul_comm]
      exact (div_lt_iff₀ hr).mp h
    rw [mul_div_cancel₀ _ hd']
    exact hc
  have dense : DenseRange (finiteEmbedding w) := by
    change DenseRange (FinitePlace.embedding w.maximalIdeal)
    exact UniformSpace.Completion.denseRange_coe
  obtain ⟨b,ht',⟨t,rfl⟩⟩ := (show Dense (Set.range (finiteEmbedding w)) from dense).inter_open_nonempty T ht ⟨_,hm'⟩
  have e := he t
  rw [hr' (show finiteEmbedding w t ∈ Metric.ball (0:K) r by
    rw [Metric.mem_ball,dist_zero_right]; exact ht'.1),D.hψ,← mul_assoc] at e
  exact ht'.2 (mul_right_cancel₀ hy' (e.symm.trans (one_mul _).symm))

theorem tt_unit_fixed (a : Kˣ) (ha : ‖a.val‖ = 1) :
    D.D.ρ i (originalEquiv w D (localClass (mellinUnit a⁻¹))) (D.h i) = D.h i := by
  have hs : originalEquiv w D (localClass (mellinUnit a⁻¹)) =
      (D.H.e (projAt w (deltaShiftRep w a.val a.ne_zero)))⁻¹ := by
    apply inv_injective
    change (originalEquiv w D (shiftAt w (a⁻¹).val (a⁻¹).ne_zero))⁻¹ = _
    simp only [Units.val_inv_eq_inv_val]
    rw [inv_inv,← map_inv,shift_inv]
    simp only [inv_inv]
    rw [shiftAt]
    change D.H.e ((pglAtHomeo w).symm (pglAtHomeo w _)) = _
    rw [Homeomorph.symm_apply_apply]
  apply ext_inner_left ℂ
  intro u
  rw [D.P.iso,D.P.iso,hs]
  apply integral_congr_ae
  filter_upwards with z
  have dil : D.P.W i (D.D.ρ i (D.H.e (projAt w (deltaShiftRep w a.val a.ne_zero)))⁻¹ (D.h i)) z =
      D.P.W i (D.h i) (z/a.val) := D.dilate i a.val a.ne_zero z
  rw [dil,D.H.vector]
  have he : z / a.val ∈ unitShell w ↔ z ∈ unitShell w := by
    change ‖z / a.val‖ = 1 ↔ ‖z‖ = 1
    rw [norm_div,ha,div_one]
  simp [unitIndicator,Set.indicator,he]

theorem tt_smooth_translate (g : D.D.G)
    (smooth : ∀ᶠ k in 𝓝 (1:D.D.G), D.D.ρ i k (D.h i) = D.h i) :
    ∀ᶠ b in 𝓝 (0:K), D.D.ρ i (D.P.N b) (D.D.ρ i g (D.h i)) = D.D.ρ i g (D.h i) := by
  have h0 : D.P.N 0 = 1 := by
    apply mul_left_cancel (a:=D.P.N 0)
    rw [← place_unip_add,zero_add,mul_one]
  have ht : Tendsto (fun b => g⁻¹ * D.P.N b * g) (𝓝 (0:K)) (𝓝 1) := by
    simpa [h0] using (((continuous_const.mul D.P.continuous).mul continuous_const :
      Continuous (fun b => g⁻¹ * D.P.N b * g)).tendsto 0)
  filter_upwards [ht.eventually smooth] with b hb
  calc
    _ = D.D.ρ i g (D.D.ρ i (g⁻¹ * D.P.N b * g) (D.h i)) := by
      rw [← D.D.rep,← D.D.rep,← mul_assoc,mul_inv_cancel_left]
    _ = _ := by rw [hb]

theorem tt_weyl_bound [Countable F] (W₁ : LocalPGL K → ℂ)
    (model : ∀ (x : Kˣ) g, W₁ (localClass (mellinUnit x) * g) =
      whittakerAt w D i (D.D.ρ i (originalEquiv w D g) (D.h i)) x.val)
    (smooth : ∀ᶠ k in 𝓝 (1:D.D.G), D.D.ρ i k (D.h i) = D.h i) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : Kˣ, ‖W₁ (localClass (mellinUnit x) * ttWeylClass K)‖ ≤ C ∧
      (W₁ (localClass (mellinUnit x) * ttWeylClass K) ≠ 0 → ‖x.val‖ ≤ C) := by
  simp_rw [model]
  refine tt_kirillov_smooth_bound w D i _ ?_ (tt_smooth_translate w D i _ smooth)
  intro x y hxy
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (by rw [← hxy,hx,norm_zero])
    rw [hx,hy]
  have hy := norm_ne_zero_iff.mp (hxy.symm.trans_ne (norm_ne_zero_iff.mpr hx))
  have hd : D.Δ ≠ 0 := delta_ne w (placeModel w D)
  let X : Kˣ := Units.mk0 (D.Δ*x) (mul_ne_zero hd hx)
  let Y : Kˣ := Units.mk0 (D.Δ*y) (mul_ne_zero hd hy)
  let a := X / Y
  have ha : ‖a.val‖ = 1 := by
    rw [show a = X / Y from rfl,Units.val_div_eq_div_val,norm_div]
    apply (div_eq_one_iff_eq (norm_ne_zero_iff.mpr Y.ne_zero)).mpr
    change ‖D.Δ*x‖ = ‖D.Δ*y‖
    rw [norm_mul,norm_mul,hxy]
  have eq : localClass (mellinUnit X) * ttWeylClass K =
      localClass (mellinUnit Y) * (ttWeylClass K * localClass (mellinUnit a⁻¹)) := by
    rw [tt_weyl_diagonal,← mul_assoc,← map_mul,← mellinUnit_mul,
      show Y * a = X by unfold a; rw [mul_comm,div_mul_cancel]]
  have e := congrArg W₁ eq
  simp only [model,map_mul,D.D.rep,tt_unit_fixed w D i a ha,whittakerAt,X,Y,
    Units.val_mk0,inv_mul_cancel_left₀ hd] at e
  exact e

end Exceptional

theorem tt_weyl_rotation (v : V) :
    (ttWeylGlobal F).2 v = realClass (klRotation (-(Real.pi/2))) := by
  rw [tt_weyl_real]
  change realClass (ttWeylUnit ℝ) = _
  apply congrArg realClass
  apply Units.ext
  change mixed (0:ℝ) = klRotationMat _
  simp [mixed,klRotationMat]

variable (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (hm : ∀ w (hw : w ∈ E) (x : (fieldAt w)ˣ) g,
      W w (localClass (mellinUnit x) * g) = whittakerAt w (L w hw) (σ w hw)
        ((L w hw).D.ρ (σ w hw) (originalEquiv w (L w hw) g) ((L w hw).h (σ w hw))) x.val)
    (sm : ∀ w (hw : w ∈ E), ∀ᶠ k in 𝓝 (1:(L w hw).D.G),
      (L w hw).D.ρ (σ w hw) k ((L w hw).h (σ w hw)) = (L w hw).h (σ w hw))

omit [IsTotallyReal F] in
include hm in
theorem tt_model_shell (w : P) (hw : w ∈ E) (y : fieldAt w) (hy : y ≠ 0) :
    W w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y := by
  have t := hm w hw (Units.mk0 y hy) 1
  rw [mul_one,map_one,packetBad_one] at t
  exact t

omit [IsTotallyReal F] in
include hm sm in
theorem tt_both_extensions [Countable F] (ha : ∀ w ∉ E, ‖(α w:ℂ)‖ = 1)
    (tables : ∀ w ∉ E, MixedSphericalTable w (W w) (α w)) (j : Bool) (a : ℂ) :
    HasCompactSupport (fun z => a * ttFiniteExtension (ttShiftProfile W j) z) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z, ‖a * ttFiniteExtension (ttShiftProfile W j) z‖ ≤ B := by
  have bad (w : P) (hw : w ∈ E) : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : (fieldAt w)ˣ,
      ‖ttShiftProfile W j w x‖ ≤ C ∧ (ttShiftProfile W j w x ≠ 0 → ‖x.val‖ ≤ C) := by
    cases j
    · simp only [ttShiftProfile,Bool.false_eq_true,if_false,tt_model_shell E W L σ hm w hw]
      exact tt_shell_bound w (L w hw) (σ w hw)
    exact tt_weyl_bound w (L w hw) (σ w hw) (W w) (hm w hw) (sm w hw)
  obtain ⟨hc,B,hB,hb⟩ := tt_whittaker_extend E W α ha tables j bad
  refine ⟨hc.comp_left (g:=(a * ·)) (mul_zero _),‖a‖*B,mul_nonneg (norm_nonneg _) hB,?_⟩
  intro z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)

local notation "G" => Additive Fˣ
local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) (S : Set (AdeleRing (𝓞 F) F))
    (φ : TraceQuotient F → ℂ) (h : InfinitePlace F → ℕ)
    (R : InfinitePlace F → RealPGL → ℂ)

/- Use the Eulerian factorization and the single automorphic expansion
of Cogdell §1.1.1, as in HilbertTTWhittakerPeriod. The rotation law is
in the normalization of Knightly–Li Prop. 3.1, HilbertRealRotation. -/
include hm sm in
theorem tt_selected_extension [Countable F] (ha : ∀ w ∉ E, ‖(α w:ℂ)‖ = 1)
    (tables : ∀ w ∉ E, MixedSphericalTable w (W w) (α w))
    (profile : ∀ v y hy, R v (mellinDiag y hy) = lowestWhittaker (h v) y)
    (rot : ∀ v g θ, R v (g * realClass (klRotation θ)) =
      Complex.exp (θ * Complex.I) ^ (2*h v) * R v g)
    (a : ℂ) (factor : ∀ g : TraceGroup F, whittakerAxis ψ ξ S φ g =
      a * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v)))
    (fourier : ∀ g : TraceGroup F, φ (leftProjection (diagonalPGL F).range g) =
      ∑' b : G, whittakerAxis ψ ξ S φ
        (mellinRepresentative (Units.map (algebraMap F A).toMonoidHom b.toMul) * g))
    (Lfin : ℂ → ℂ) (hf : Differentiable ℂ Lfin) (ray : MixedEulerRay E α Lfin) :
    TTSelectedWhittaker E L σ α ξ S φ h Lfin := by
  let p := fun v => Complex.exp ((-(Real.pi/2):ℝ) * Complex.I) ^ (2*h v)
  let c (j : Bool) := if j then a * ∏ v, p v else a
  let f := fun j z => c j * ttFiniteExtension (ttShiftProfile W j) z
  have hb (j : Bool) := tt_both_extensions E W α L σ hm sm ha tables j (c j)
  obtain ⟨h₀,B₀,hB₀,b₀⟩ := hb false
  obtain ⟨h₁,B₁,_,b₁⟩ := hb true
  have real (y : U) (v : V) : R v ((mellinRepresentative y).2 v) =
      lowestWhittaker (h v) (realAxisCoord v y.val) := by
    rw [mellinRepresentative_real,profile]
  refine ⟨hf,ray,ha,?_,⟨f,max B₀ B₁,le_max_of_le_left hB₀,?_,?_,?_⟩,
    W,R,tt_model_shell E W L σ hm,profile,tables,a,factor⟩
  · intro y
    refine (fourier (mellinRepresentative y)).trans ?_
    apply tsum_congr
    intro b
    rw [← mellinRepresentative_mul]
    rfl
  · intro j
    cases j
    · exact ⟨h₀,fun z => le_max_of_le_left (b₀ z)⟩
    exact ⟨h₁,fun z => le_max_of_le_right (b₁ z)⟩
  · intro y
    unfold f
    rw [factor,tt_extension_eval,mul_assoc]
    simp_rw [real]
    rfl
  have shift (y : U) : whittakerAxis ψ ξ S φ (mellinRepresentative y * ttWeylGlobal F) =
      f true y.val.2 * ∏ v, lowestWhittaker (h v) (realAxisCoord v y.val) := by
    have ef (w : P) : W w ((mellinRepresentative y * ttWeylGlobal F).1 w) =
        ttShiftProfile W true w (mellinFiniteUnit w y) := by
      change W w ((mellinRepresentative y).1 w * (ttWeylGlobal F).1 w) = _
      rw [tt_weyl_finite]
      rfl
    have er (v : V) : R v ((mellinRepresentative y * ttWeylGlobal F).2 v) =
        p v * lowestWhittaker (h v) (realAxisCoord v y.val) := by
      change R v ((mellinRepresentative y).2 v * (ttWeylGlobal F).2 v) = _
      rw [tt_weyl_rotation,rot,real]
    unfold f
    rw [factor,tt_extension_eval]
    simp_rw [ef,er]
    rw [prod_mul_distrib]
    change _ = a * (∏ v, p v) * _ * _
    ring
  intro y
  rw [tt_weyl_transport,fourier]
  refine Eq.trans ?_ ((Additive.toMul : G ≃ Fˣ).tsum_eq (fun b =>
    f true (algebraMap F Af (b:F) * y.val.2) *
      ∏ v, lowestWhittaker (h v) (realAxisCoord v (algebraMap F A (b:F) * y.val))))
  apply tsum_congr
  intro b
  rw [← mul_assoc,← mellinRepresentative_mul,shift]
  rfl


/- This supplies sm directly from the levels quantified in
tt_whittaker_packet, including lines with zero multiplier. -/
omit [IsTotallyReal F] in
theorem tt_levels_smooth {ι : Type} {l : Finset ι}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω}
    (levels : TraceLevels E mixedTraceChar L component l) (i : ι) (hi : i ∈ l)
    (w : P) (hw : w ∈ E) :
    ∀ᶠ k in 𝓝 (1:(L w hw).D.G), (L w hw).D.ρ (component w hw i) k
      ((L w hw).h (component w hw i)) = (L w hw).h (component w hw i) := by
  let v : E := ⟨w,hw⟩
  have ho := (levels.family v).opn (levels.R v)
  have hn := ho.mem_nhds (((levels.family v).levels (levels.R v)).one_mem)
  filter_upwards [hn] with k hk
  exact levels.shell_mem i hi v k hk
end QuadraticTwists.Hilbert.Hecke
