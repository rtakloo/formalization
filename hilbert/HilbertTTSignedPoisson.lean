import HilbertTTShiftMassPoisson
import HilbertTTCutoffCostUniform

/-! §27, lines 6331–6334 and 6375–6409. (eq:qpois) on every signed box.
At an active place the two coordinates have the same sign. On a negative
box the cutoff axis and the phase are the reflections of the positive ones
with all embedded data negated. Reflection preserves the axis data, so the
Poisson bound holds for both sign patterns with one constant, in the form
`V (P ∏ (L_v')⁻¹ + 2(4^d+1) P K^{-B})`, `P = c_b^d/cov`. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Real Finset Oscillation Phase MeasureTheory
open scoped Classical nonZeroDivisors ContDiff
set_option maxHeartbeats 1600000

theorem tt_axis_reflect {l c : ℝ} {b : ℕ} (a : LocalAxis l c b) :
    ∃ a' : LocalAxis l c b, a'.p = (fun s => a.p (-s)) ∧ a'.f = (fun s => a.f (-s)) := by
  have hw : wave (fun s => a.p (-s)) * (fun s => a.f (-s)) =
      fun s => (wave a.p * a.f) (-s) := rfl
  refine ⟨{ p := fun s => a.p (-s), f := fun s => a.f (-s),
            compact := a.compact.comp_homeomorph (Homeomorph.neg ℝ),
            smooth := a.smooth.comp contDiff_neg,
            regular := ?_, basic := ?_, zero := ?_, last := ?_ },rfl,rfl⟩
  · intro s hs
    have h2 : -s ∈ tsupport a.f :=
      map_mem_closure (f := fun x : ℝ => -x) continuous_neg hs (fun x hx => hx)
    exact (a.regular (-s) h2).comp s contDiff_neg.contDiffAt
  · exact (integral_neg_eq_self (fun s => ‖a.f s‖) volume).trans_le a.basic
  · intro hl
    have h : osc (fun s => a.p (-s)) (fun s => a.f (-s)) = osc a.p a.f :=
      integral_neg_eq_self (fun x => wave a.p x * a.f x) volume
    rw [h]
    exact a.zero hl
  · rw [hw]
    exact (tt_reflect_norm b (wave a.p * a.f)).trans_le a.last

theorem tt_neg_angle_real (c : ℝ) {x h j y W : ℝ} (hW : 0 < W) (h1 : x < 0) (h2 : x+h < 0)
    (h3 : x+j < 0) (h4 : x+j+h < 0) (h5 : y < 0) (h6 : y-h < 0) :
    (c*arctan (√(|x+j+h|/|y-h|)) - c*arctan (√(|x+j|/|y|))) -
      (c*arctan (√(|x+h|/|y-h|)) - c*arctan (√(|x|/|y|))) =
    c * diff phase (-h) (-j) (-x) (W*(-(y/W))) := by
  rw [abs_of_neg h1,abs_of_neg h2,abs_of_neg h3,abs_of_neg h4,abs_of_neg h5,abs_of_neg h6]
  have e0 : W*(-(y/W)) = -y := by
    field_simp
    ring
  unfold diff phase
  rw [e0,show -x+-h+-j = -(x+j+h) by ring,show -y- -h = -(y-h) by ring,
    show -x+-h = -(x+h) by ring,show -x+-j = -(x+j) by ring]
  ring

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J₀" => FractionalIdeal (𝓞 F)⁰ F

theorem tt_actual_angle_neg {Z : Finset F} {z w h j : F} {v : V} {W : ℝ}
    (n : ℕ) (b : Bool) (hw : 0 < W) (hz : z ∈ ttStar Z h j)
    (hx : ∀ x ∈ Z, a₀ x v < 0) (hh : |a₀ h v| ≤ W/4) (hy : a₀ w v ≤ -(W/2)) :
    ttDoublePhase (fun x y => ttLocalAngle n true b (|a₀ x v| / |a₀ y v|)) h j z w =
      (if b then 1 else -1)*(2*(n:ℝ)) *
      diff phase (-a₀ h v) (-a₀ j v) (-a₀ z v) (W*(-(a₀ w v/W))) := by
  obtain ⟨ha,hb,hc,hd⟩ := mem_filter.mp hz
  have e1 : a₀ (z+h) v = a₀ z v + a₀ h v := by simp [arch]
  have e2 : a₀ (z+j) v = a₀ z v + a₀ j v := by simp [arch]
  have e3 : a₀ (z+j+h) v = a₀ z v + a₀ j v + a₀ h v := by simp [arch]
  have e4 : a₀ (w-h) v = a₀ w v - a₀ h v := by simp [arch]
  have h2 := hx _ hb
  have h3 := hx _ hc
  have h4 := hx _ hd
  rw [e1] at h2
  rw [e2] at h3
  rw [e3] at h4
  have h6 : a₀ w v - a₀ h v < 0 := by linarith [(abs_le.mp hh).1]
  simp only [ttDoublePhase,ttSkewPhase,ttLocalAngle,if_true,e1,e2,e3,e4]
  exact tt_neg_angle_real _ hw (hx _ ha) h2 h3 h4 (by linarith) h6

theorem tt_active_axis_neg (A : Finset V) (k U W : V → ℝ) {Z : Finset F} {z h j : F}
    {v : V} (b : ℕ) (sg : Bool) (hv : v ∈ A) (hk : 0 ≤ k v) (hu : 0 < U v) (hw : 0 < W v)
    (hz : z ∈ ttStar Z h j) (hx : ∀ x ∈ Z, -a₀ x v ∈ Set.Icc (U v) (2*U v))
    (hh : |a₀ h v| ≤ W v/4) :
    ∃ a : LocalAxis (max 1 (ttActualEll A k U W h j v)) (axisCost b (ttCutoffAxis false)) b,
      a.p = (fun s => (if sg then 1 else -1)*k v *
        diff phase (-a₀ h v) (-a₀ j v) (-a₀ z v) (W v*(-s))) ∧
      a.f = ttCutoffAxis false := by
  obtain ⟨hf,hc,hs⟩ := tt_cutoff_axis true
  obtain ⟨ha,hb,hc',hd⟩ := mem_filter.mp hz
  have e1 : -a₀ z v + -a₀ h v = -a₀ (z+h) v := by
    simp only [arch,map_add]
    ring
  have e2 : -a₀ z v + -a₀ j v = -a₀ (z+j) v := by
    simp only [arch,map_add]
    ring
  have e3 : -a₀ z v + -a₀ h v + -a₀ j v = -a₀ (z+j+h) v := by
    simp only [arch,map_add]
    ring
  have hx' : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1,
      -a₀ z v + t*(-a₀ h v) + u*(-a₀ j v) ∈ Set.Icc (U v/4) (4*U v) := by
    intro t ht u hu'
    have hm := rectangle (h := -a₀ h v) (j := -a₀ j v) ht hu' (hx z ha)
      (by rw [e1]; exact hx _ hb) (by rw [e2]; exact hx _ hc') (by rw [e3]; exact hx _ hd)
    constructor <;> linarith [hm.1,hm.2]
  have hy : ∀ s ∈ tsupport (ttCutoffAxis true), ∀ t ∈ Set.Icc (0:ℝ) 1,
      W v*s-t*(-a₀ h v) ∈ Set.Icc (W v/4) (4*W v) := by
    intro s h' t ht
    have hs' : s ∈ Set.Icc (1/2:ℝ) 3 := by simpa [ttCutoffSign] using hs s h'
    have hm : |t*a₀ h v| ≤ W v/4 := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hh
    constructor <;> nlinarith [(abs_le.mp hm).1,(abs_le.mp hm).2,hs'.1,hs'.2,
      mul_nonneg hw.le (sub_nonneg.mpr hs'.1),mul_nonneg hw.le (sub_nonneg.mpr hs'.2)]
  have he : max 1 (scale ((if sg then 1 else -1)*k v) (-a₀ h v) (-a₀ j v) (U v) (W v)) =
      max 1 (ttActualEll A k U W h j v) := by
    rw [tt_scale_ell _ _ _ hu hw,show |(if sg then (1:ℝ) else -1)*k v| = k v by
      cases sg <;> simp [abs_of_nonneg hk]]
    simp only [ttActualEll,if_pos hv,ttEll,neg_mul_neg]
  obtain ⟨a₁,hp₁,hf₁⟩ := tt_axis_reflect
    (uniformAxis ((if sg then 1 else -1)*k v) b hc hf hu hw hx' hy)
  obtain ⟨a,hp,hf'⟩ := tt_axis_cast he (tt_cutoff_cost_sign b false).symm a₁
  refine ⟨a,hp.trans (hp₁.trans rfl),hf'.trans (hf₁.trans ?_)⟩
  funext s
  show ttCutoffAxis true (-s) = ttCutoffAxis false s
  simp [ttCutoffAxis,ttCutoffReal,ttCutoffSign]

def ttSignedPhase (act σ sg : V → Bool) (n : V → ℕ) (W : V → ℝ) (z h j : F) (v : V)
    (s : ℝ) : ℝ :=
  if act v then (if sg v then 1 else -1)*(2*(n v:ℝ)) *
    (if σ v then diff phase (a₀ h v) (a₀ j v) (a₀ z v) (W v*s)
      else diff phase (-a₀ h v) (-a₀ j v) (-a₀ z v) (W v*(-s))) else 0

def ttSignedKernel (act σ sg : V → Bool) (n : V → ℕ) (W : V → ℝ) (z h j : F)
    (x : V → ℝ) : ℂ :=
  ∏ v, wave (ttSignedPhase act σ sg n W z h j v) (x v/W v) * ttCutoffAxis (σ v) (x v/W v)

theorem tt_signed_axes (act σ sg : V → Bool) (n : V → ℕ) (U W : V → ℝ)
    {Z : Finset F} {z h j : F} (b : ℕ) (hu : ∀ v, 0 < U v) (hw : ∀ v, 0 < W v)
    (hz : z ∈ ttStar Z h j)
    (hx : ∀ v, act v = true → ∀ x ∈ Z,
      ttCutoffSign (σ v) (a₀ x v) ∈ Set.Icc (U v) (2*U v))
    (hh : ∀ v, act v = true → |a₀ h v| ≤ W v/4) :
    ∃ a : ∀ v, LocalAxis (ttBand act n U W h j v) (axisCost b (ttCutoffAxis (σ v))) b,
      packet a W = ttSignedKernel act σ sg n W z h j := by
  have key (v : V) : ∃ a : LocalAxis (ttBand act n U W h j v)
      (axisCost b (ttCutoffAxis (σ v))) b,
      a.p = ttSignedPhase act σ sg n W z h j v ∧ a.f = ttCutoffAxis (σ v) := by
    by_cases hv : act v = true
    · have hmem : v ∈ ttActive act := mem_filter.mpr ⟨mem_univ v,hv⟩
      have hx0 := hx v hv
      rcases hσ : σ v with _ | _
      · rw [hσ] at hx0
        obtain ⟨a,hp,hf⟩ := tt_active_axis_neg (ttActive act) (fun v => 2*(n v:ℝ)) U W b
          (sg v) hmem (by positivity) (hu v) (hw v) hz
          (fun x hx' => by simpa [ttCutoffSign] using hx0 x hx') (hh v hv)
        refine ⟨a,hp.trans ?_,hf⟩
        funext s
        simp [ttSignedPhase,hv,hσ]
      · rw [hσ] at hx0
        obtain ⟨a,hp,hf⟩ := tt_active_axis (ttActive act) (fun v => 2*(n v:ℝ)) U W b
          (sg v) hmem (by positivity) (hu v) (hw v) hz
          (fun x hx' => by simpa [ttCutoffSign] using hx0 x hx') (hh v hv)
        refine ⟨a,hp.trans ?_,hf⟩
        funext s
        simp [ttSignedPhase,hv,hσ]
    · obtain ⟨a,hp,hf⟩ := tt_flat_axis b (σ v)
      have hl : (1:ℝ) = ttBand act n U W h j v := by
        simp [ttBand,ttActualEll,ttActive,hv]
      obtain ⟨a',hp',hf'⟩ := tt_axis_cast hl rfl a
      refine ⟨a',hp'.trans (hp.trans ?_),hf'.trans hf⟩
      funext s
      simp [ttSignedPhase,hv]
  choose a hp hf using key
  refine ⟨a,?_⟩
  funext x
  simp only [packet,ttSignedKernel,Pi.mul_apply,hp,hf]

theorem tt_signed_kernel_eq (act σ sg : V → Bool) (n : V → ℕ) (U W : V → ℝ)
    {Z : Finset F} {z h j : F} (w : F) (hu : ∀ v, 0 < U v) (hw : ∀ v, 0 < W v)
    (hz : z ∈ ttStar Z h j)
    (hx : ∀ v, act v = true → ∀ x ∈ Z,
      ttCutoffSign (σ v) (a₀ x v) ∈ Set.Icc (U v) (2*U v))
    (hh : ∀ v, act v = true → |a₀ h v| ≤ W v/4) :
    ttSignedKernel act σ sg n W z h j (a₀ w) =
      (ttOmega σ W (a₀ w):ℂ) * ttOsc (ttDoublePhase (ttGlobalAngle act sg n) h j z w) := by
  have hd : ttDoublePhase (ttGlobalAngle act sg n) h j z w =
      ∑ v, ttDoublePhase (fun x y => ttLocalAngle (n v) (act v) (sg v)
        (|a₀ x v|/|a₀ y v|)) h j z w := by
    simp only [ttDoublePhase,ttSkewPhase,ttGlobalAngle,sum_sub_distrib]
  rw [(tt_omega_bounds σ W (a₀ w)).2.2,hd,ttOsc,Complex.ofReal_sum,sum_mul,Complex.exp_sum,
    ← prod_mul_distrib,ttSignedKernel]
  refine prod_congr rfl fun v _ => ?_
  by_cases hc : ttCutoffAxis (σ v) (a₀ w v/W v) = 0
  · rw [hc,mul_zero,zero_mul]
  rw [mul_comm]
  congr 1
  by_cases hv : act v = true
  · have hr := tt_cutoff_range (σ v) (a₀ w v/W v) (fun e => hc (by simp [ttCutoffAxis,e]))
    have hx0 := hx v hv
    rcases hσ : σ v with _ | _
    · rw [hσ] at hr hx0
      have hy : a₀ w v ≤ -(W v/2) := by
        have h1 : (1/2:ℝ) ≤ -(a₀ w v/W v) := by simpa [ttCutoffSign] using hr.1
        rw [← neg_div,le_div_iff₀ (hw v)] at h1
        linarith
      have hneg : ∀ x ∈ Z, a₀ x v < 0 := by
        intro x hx'
        have h1 : U v ≤ -a₀ x v := by simpa [ttCutoffSign] using (hx0 x hx').1
        linarith [hu v]
      have ht := tt_actual_angle_neg (n v) (sg v) (hw v) hz hneg (hh v hv) hy
      have hp : ttSignedPhase act σ sg n W z h j v (a₀ w v/W v) =
          (if sg v then 1 else -1)*(2*(n v:ℝ)) *
            diff phase (-a₀ h v) (-a₀ j v) (-a₀ z v) (W v*(-(a₀ w v/W v))) := by
        simp [ttSignedPhase,hv,hσ]
      rw [hv,ht,wave,hp]
    · rw [hσ] at hr hx0
      have hy : W v/2 ≤ a₀ w v := by
        have h1 : (1/2:ℝ) ≤ a₀ w v/W v := by simpa [ttCutoffSign] using hr.1
        rw [le_div_iff₀ (hw v)] at h1
        linarith
      have hpos : ∀ x ∈ Z, 0 < a₀ x v := by
        intro x hx'
        have h1 : U v ≤ a₀ x v := by simpa [ttCutoffSign] using (hx0 x hx').1
        linarith [hu v]
      have ht := tt_actual_angle (n v) (sg v) (hw v) hz hpos (hh v hv) hy
      have hp : ttSignedPhase act σ sg n W z h j v (a₀ w v/W v) =
          (if sg v then 1 else -1)*(2*(n v:ℝ)) *
            diff phase (a₀ h v) (a₀ j v) (a₀ z v) (W v*(a₀ w v/W v)) := by
        simp [ttSignedPhase,hv,hσ]
      rw [hv,ht,wave,hp]
  · simp [wave,ttSignedPhase,ttLocalAngle,hv,ttDoublePhase,ttSkewPhase]

theorem tt_qpois_signed (I : J₀ˣ) : ∃ c : ℝ, 0 < c ∧
    ∀ (act σ sg : V → Bool) (n : V → ℕ) (U W H J : V → ℝ) (Z Y R Q : Finset F)
      (b : ℕ) (K τ B : ℝ),
    (∀ v, 0 < U v) → (∀ v, 0 < W v) →
    (∀ v, act v = true → ∀ x ∈ Z, ttCutoffSign (σ v) (a₀ x v) ∈ Set.Icc (U v) (2*U v)) →
    (∀ v, act v = true → H v ≤ W v/4) →
    (∀ y, y ∈ Y ↔ y ∈ groupOf I.val ∧ ∀ v, |a₀ y v| ≤ 3*W v) →
    (∀ h ∈ R, ∀ v, |a₀ h v| ≤ H v) → (∀ j ∈ Q, ∀ v, |a₀ j v| ≤ J v) →
    1 ≤ K → d+1 ≤ b → K^τ * ttBandCap act n U W H J ≤ ∏ v, W v →
    1 < c*K^(τ/2:ℝ) → B ≤ τ/(2*d) * b →
    (∀ h ∈ R, ∀ j ∈ Q, ∀ z ∈ ttStar Z h j,
      HasSum (fun ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val) =>
        transform (ttSignedKernel act σ sg n W z h j) (a₀ ξ.val)/(idealCov I:ℂ))
        (∑' w : groupOf I.val, ttSignedKernel act σ sg n W z h j (a₀ w.val))) →
    let P := (axisCost b (ttCutoffAxis true))^d/idealCov I
    0 ≤ P ∧ ∀ h ∈ R, ∀ j ∈ Q, ∀ z ∈ ttStar Z h j,
      ‖∑ w ∈ Y, ((fun w => ttOmega σ W (a₀ w)) w:ℂ) *
          ttOsc (ttDoublePhase (ttGlobalAngle act sg n) h j z w)‖ ≤
        (∏ v, W v)*(P*(∏ v, max 1 (ttActualEll (ttActive act)
          (fun v => 2*(n v:ℝ)) U W h j v))⁻¹+2*((4:ℝ)^d+1)*(P*K^(-B))) := by
  obtain ⟨c,hc,hp⟩ := ideal_poisson I
  refine ⟨c,hc,?_⟩
  intro act σ sg n U W H J Z Y R Q b K τ B hu hw hx hH hY hR hQ hk hb cap small order hsum
  intro P
  have hK : 0 < K := zero_lt_one.trans_le hk
  refine ⟨div_nonneg (pow_nonneg (axisCost_nonneg _ _) _) (idealCov_pos I).le,?_⟩
  intro h hh j hj z hz
  have hh' : ∀ v, act v = true → |a₀ h v| ≤ W v/4 := fun v hv => (hR h hh v).trans (hH v hv)
  obtain ⟨_,hcap⟩ := tt_band_cap act n U W H J h j hu hw (hR h hh) (hQ j hj)
  obtain ⟨a,ha⟩ := tt_signed_axes act σ sg n U W b hu hw hz hx hh'
  have hm := hp (Classical.arbitrary V) a W hk (fun v => axisCost_nonneg _ _) hw
    (fun v => le_max_left _ _) hb
    ((mul_le_mul_of_nonneg_left hcap (rpow_nonneg hK.le τ)).trans cap) small order
    (by rw [ha]; exact hsum h hh j hj z hz)
  simp only [ha,(tt_cutoff_cost_uniform b σ).1] at hm
  have he : ∑' w : groupOf I.val, ttSignedKernel act σ sg n W z h j (a₀ w.val) =
      ∑ w ∈ Y, (ttOmega σ W (a₀ w):ℂ) *
        ttOsc (ttDoublePhase (ttGlobalAngle act sg n) h j z w) := by
    rw [tsum_congr fun w : groupOf I.val =>
      tt_signed_kernel_eq act σ sg n U W w.val hu hw hz hx hh']
    refine tt_lattice_tsum (groupOf I.val) Y (fun w => (ttOmega σ W (a₀ w):ℂ) *
      ttOsc (ttDoublePhase (ttGlobalAngle act sg n) h j z w)) (fun y hy => ((hY y).mp hy).1) ?_
    intro y hi hn
    have h0 : ttOmega σ W (a₀ y) = 0 := Classical.byContradiction fun e =>
      hn ((hY y).mpr ⟨hi,fun v => (tt_omega_support σ W _ hw e v).2⟩)
    simp only [h0,Complex.ofReal_zero,zero_mul]
  rw [he] at hm
  refine hm.trans_eq ?_
  simp only [P,ttBand]
  ring

end QuadraticTwists.Hilbert.Hecke
