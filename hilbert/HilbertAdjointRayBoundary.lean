import HilbertHarmonicIndexedRay
import HilbertIdealConeTiles

/-! §29, lines 6736–6742 and 6920–6958. Recover the incomplete
adjoint value from the regularized finite Rankin–Selberg product.
No continuity or nonvanishing of the adjoint value is assumed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset
open scoped Classical Topology ComplexConjugate
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem adjoint_factor_real_norm (w : P) (a : ℂˣ) (ha : ‖(a:ℂ)‖ = 1)
    (x : ℝ) (hx : 1 < x) :
    (‖adjointEulerFactor w a x‖:ℂ) = adjointEulerFactor w a x := by
  let q := (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
  have hq : 1 < q := by
    unfold q
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  let r := q^(-x)
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have eq : adjointPrimePower w x = (r:ℂ) := by
    unfold r
    rw [Complex.ofReal_cpow (zero_lt_one.trans hq).le,Complex.ofReal_neg]
    simp [q,adjointPrimePower]
  let z := (1 - (a:ℂ)^2*(r:ℂ))⁻¹
  have form : adjointEulerFactor w a x = z * conj z * ↑((1-r)⁻¹) := by
    change (1 - (a:ℂ)^2*adjointPrimePower w x)⁻¹ *
      (1 - ((a:ℂ)^2)⁻¹*adjointPrimePower w x)⁻¹ * (1-adjointPrimePower w x)⁻¹ = _
    simp only [eq,z,map_inv₀,map_sub,map_one,map_mul,map_pow,Complex.conj_ofReal,
      inv_pow,Complex.inv_eq_conj ha,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one]
    rw [Complex.inv_eq_conj (show ‖(a:ℂ)^2‖ = 1 by rw [norm_pow,ha,one_pow]),map_pow]
  rw [form,Complex.mul_conj,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Complex.normSq_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hr.le)))]

variable (E : Finset (FinitePlace F)) {a : FinitePlace F → ℂˣ} {β : FinitePlace F × Fin 3 → ℂ}
    (ha : ∀ w ∉ E, ‖(a w : ℂ)‖ = 1)
    (hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) (hm : adjointTripleMatch E a β)

include ha in
theorem adjoint_log_exp_real (x : ℝ) (hx : 1 < x) :
    (‖Complex.exp (adjointEulerLog E a x)‖:ℂ) = Complex.exp (adjointEulerLog E a x) := by
  have hp := (adjoint_euler_log_bound E a ha x hx x le_rfl).1
  refine tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp hp.norm)
    (hp.congr' ?_)
  filter_upwards with t
  simp only [Function.comp_apply,norm_prod,Complex.ofReal_prod]
  exact prod_congr rfl fun w _ => (adjoint_factor_real_norm _ _ (ha _ w.property) x hx).symm

include ha hm in
theorem adjoint_full_ray_prod (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun w => adjointTriple β w s)
      (Complex.exp (adjointEulerLog E a s) / adjointDeletion E β s) := by
  let f := fun w : P => adjointTriple β w s
  have hc : HasProd (fun w : {w : P // w ∉ E} => f w.val)
      (Complex.exp (adjointEulerLog E a s)) :=
    (adjoint_euler_log_bound E a ha s.re hs s le_rfl).1.congr_fun fun w =>
      adjoint_triple_good E hm _ w.property _
  have hp := HasProd.compl_mul (s:=(E : Set P)) (f:=f) hc (E.hasProd f)
  unfold f at hp
  rw [adjoint_triple_bad,← div_eq_mul_inv] at hp
  exact hp

variable [IsTotallyReal F]
local notation "κ" => idealClassResidue F

/-- The finite Rankin–Selberg normalization, with its single pole
removed. The local data on E retain the three adjoint roots. -/
def adjointRankinRegular (β : P × Fin 3 → ℂ) (s : ℂ) : ℂ :=
  (s-1) * ∏' w : P, (1-adjointPrimePower w s)⁻¹ * adjointTriple β w s

include ha hm in
theorem adjoint_rankin_quotient (s : ℂ) (hs : 1 < s.re) :
    adjointRankinRegular β s / ttZetaRegular F κ (s-1) =
      Complex.exp (adjointEulerLog E a s) / adjointDeletion E β s := by
  obtain ⟨hd,_,_,_,C,hc,count,_⟩ := ideal_class_count_normalized F
  obtain ⟨nz,_,hp⟩ := tt_deleted_zeta (F:=F) ∅ s hs
  rw [prod_empty,mul_one] at hp
  have hn : s - 1 ≠ 0 := sub_ne_zero.mpr fun he => by simp [he] at hs
  have hpos : 0 < (s-1).re := by simpa using hs
  rw [adjointRankinRegular,(hp.mul (adjoint_full_ray_prod E ha hm s hs)).tprod_eq,
    tt_zeta_regular hd hc count _ hpos,add_sub_cancel]
  rw [← mul_assoc,mul_div_cancel_left₀ _ (mul_ne_zero hn nz)]


include ha hb hm in
/-- Only the approach from the open half-plane is needed. The auxiliary
function is constant on its complement. No continuation to the left
is asserted by the construction. -/
theorem adjoint_rankin_boundary {ρ : ℂ}
    (pole : Tendsto (adjointRankinRegular β) (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 ρ)) (hne : ρ ≠ 0) :
    let J := ρ / (κ:ℂ) * adjointDeletion E β 1
    (J.re:ℂ) = J ∧ 0 < J.re ∧ adjointRayValue E (fun w => adjointTraceSq (a w)) J ∧
    ∃ L : ℂ → ℂ, adjointFullRay β L ∧ DifferentiableOn ℂ L {s : ℂ | 1 < s.re} ∧ ContinuousAt L 1 ∧
      L 1 = ρ / (κ:ℂ) := by
  intro J
  obtain ⟨hd,_,hk,_,C,hc,count,_⟩ := ideal_class_count_normalized F
  have kn : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  let f := fun s => Complex.exp (adjointEulerLog E a s) / adjointDeletion E β s
  let L := fun s : ℂ => if 1 < s.re then f s else ρ / (κ:ℂ)
  have atOne : L 1 = ρ / (κ:ℂ) := by simp [L]
  have agrees : Set.EqOn L f {s : ℂ | 1 < s.re} := fun s hs => if_pos hs
  have ds : DifferentiableOn ℂ L {s : ℂ | 1 < s.re} := by
    refine DifferentiableOn.congr ((adjoint_log_holomorphic E a ha).cexp.div
      (adjoint_deletion_control E β hb).1.differentiableOn ?_) agrees
    exact fun s hs => ((adjoint_deletion_control E β hb).2 s (zero_lt_one.trans hs)).1
  have ray : adjointFullRay β L := by
    refine ⟨1,fun x hx => ?_⟩
    exact (agrees (show (x:ℂ) ∈ {s : ℂ | 1 < s.re} from hx)).trans
      (adjoint_full_ray_prod E ha hm x hx).tprod_eq.symm
  have cont : ContinuousAt L 1 := by
    rw [← continuousWithinAt_univ,← Set.union_compl_self {s : ℂ | 1 < s.re},continuousWithinAt_union]
    simp only [ContinuousWithinAt,atOne]
    constructor
    · have shift : Tendsto (fun s : ℂ => s-1) (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 0) := by
        simpa using (show Continuous (fun s : ℂ => s-1) by fun_prop).continuousWithinAt
          (x:=1) (s:={s : ℂ | 1 < s.re}) |>.tendsto
      have z := (tt_zeta_deriv hd hc count).continuousAt.tendsto.comp shift
      rw [tt_zeta_zero] at z
      refine (pole.div z kn).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (adjoint_rankin_quotient E ha hm s hs).trans (agrees hs).symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (if_neg (show ¬ 1 < s.re from hs)).symm
  have t : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (1:ℝ)))
  have limit : Tendsto (fun x : ℝ => Complex.exp (adjointEulerLog E a x)) (𝓝[>] 1) (𝓝 J) := by
    have h := (cont.mul (adjoint_deletion_control E β hb).1.continuous.continuousAt).tendsto.comp t
    rw [atOne] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change L x * adjointDeletion E β x = _
    rw [agrees (show (x:ℂ) ∈ {s : ℂ | 1 < s.re} from hx)]
    exact div_mul_cancel₀ _ ((adjoint_deletion_control E β hb).2 x (zero_lt_one.trans hx)).1
  have real : (‖J‖:ℂ) = J := by
    refine tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp limit.norm)
      (limit.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (adjoint_log_exp_real E ha x hx).symm
  have hJ : J ≠ 0 := mul_ne_zero (div_ne_zero hne kn)
    ((adjoint_deletion_control E β hb).2 1 (by simp)).1
  have hRe : J.re = ‖J‖ := (congrArg Complex.re real).symm
  exact ⟨by rw [hRe,real],hRe.symm ▸ norm_pos_iff.mpr hJ,
    ⟨a,β,L,fun w hw => ⟨ha w hw,rfl⟩,hb,hm,ray,ds,cont,by rw [atOne]⟩,
    L,ray,ds,cont,atOne⟩

omit [IsTotallyReal F] in
theorem adjoint_rankin_local (G : ∀ w : P, w ∉ E → AdjointGoodData w)
    (matchG : adjointTripleMatch E (adjointNormParam E G) β) (w : P) :
    adjointSelectedValue E G (fun p => adjointTriple β p 1) w = adjointTriple β w 1 := by
  by_cases hw : w ∈ E
  · exact if_pos hw
  rw [adjointSelectedValue,if_neg hw,adjoint_norm_local_value E G _ w hw,
    adjoint_triple_good E matchG w hw,adjointNormParam,dif_pos hw]
  simp only [adjointEulerFactor,goodEuler,adjointPrimePower,adjointQ,Complex.ofReal_natCast,
    Complex.cpow_neg_one,mul_inv,inv_pow]
  ac_rfl

open MeasureTheory
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  adelicMeas adelicBorel finiteGroupTop
  realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupHausdorff finiteGroupCompact finiteGroupCountable
  finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  traceQuotientHausdorff traceQuotientOpens traceVolume_finite traceVolume_openPos
local notation "Γ" => MonoidHom.range (diagonalPGL F)
local notation "V" => InfinitePlace F
variable [Countable F] {ι : Type}

include hb in
/-- Michel–Venkatesh (2.2)–(2.5), Lemma 2.2.3, remains an input
in full finite normalization. Both the exceptional factors and the
spherical denominators use precisely the roots of the pole input. -/
theorem adjoint_indexed_rankin
    (G : ∀ w : P, w ∉ E → AdjointGoodData w)
    (matchG : adjointTripleMatch E (adjointNormParam E G) β)
    {ρ : ℂ} (pole : Tendsto (adjointRankinRegular β) (𝓝[{s : ℂ | 1 < s.re}] 1) (𝓝 ρ))
    (hne : ρ ≠ 0)
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (N : ∀ w : P, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (h : ℕ → V → ℕ) (α : ℕ → ι → P → ℂˣ)
    (η : Measure (TraceGroup F)) (m : V → Measure ℝˣ) (μ : ∀ w : P, Measure (fieldAt w)ˣ)
    (B : ∀ w, SpectralTest (N w).D (N w).h) (U : Finset P) (k : ℕ) (i : ι)
    (φ : TraceQuotient F → ℂ) (Z : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ)
    (v₀ : V) (agree : ∀ w hw, adjointTraceSq (G w hw).α = adjointTraceSq (α k i w))
    (mv :
      let T := fun w (_ : w ∈ U) => { N w with B := B w }
      (↑(∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η) : ℂ) =
        2 * adjointCompleteZeta F 2 * ↑(Real.sqrt (absDiscWW F)) / ↑κ *
        ((ρ / ↑κ) * adjointGammaFactor (fun v => 2*h k v-1+1) 1) *
        (∏ v, (↑(∫ y : ℝˣ, ‖(if v = v₀ then ttLineCoefficient U T ξ s φ else 1) *
            R v (mellinDiag y.val y.ne_zero)‖^2 ∂m v) : ℂ) /
          ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ (1+1) * Complex.Gammaℂ (1+↑(2*h k v-1+1:ℕ)-1)))) *
        (∏' w, adjointSelectedRatio w (Z w) (adjointTriple β w 1) (μ w))) :
    harmonicIndexedRay E ξ s N h α η κ m μ B U k i φ Z R := by
  have unit (w : P) (hw : w ∉ E) : ‖(adjointNormParam E G w:ℂ)‖ = 1 := by
    rw [adjointNormParam,dif_pos hw]
    exact (G w hw).ha
  obtain ⟨_,_,_,L,ray,hol,cont,hL⟩ := adjoint_rankin_boundary E unit hb matchG pole hne
  refine ⟨G,v₀,fun w => adjointTriple β w 1,β,L,agree,hb,matchG,ray,hol,cont,?_⟩
  unfold adjointEndpointCompleted
  have nz := ((adjoint_deletion_control E β hb).2 1 (by simp)).1
  rw [adjoint_triple_bad,mul_assoc (L 1),mul_inv_cancel₀ nz,mul_one,hL,
    show adjointSelectedValue E G (fun w => adjointTriple β w 1) =
      (fun w => adjointTriple β w 1) from funext (adjoint_rankin_local E G matchG)]
  exact mv

end QuadraticTwists.Hilbert.Hecke
