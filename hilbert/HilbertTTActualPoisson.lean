import HilbertTTActualBandwidth
import HilbertTTShiftCutoffSmooth
import HilbertIdealPoisson

/-! §27, lines 6375–6412, estimate (eq:qpois). The inner sum over the ideal
lattice of the smooth signed cutoff times the actual double-difference phase is
a packet of local axes: the uniform axis of bandwidth `max 1 ℓ_v` at each
active place, and a phase-free axis of bandwidth one at each inactive place.
Poisson summation on the ideal then gives the saving `∏ (L_v')⁻¹` plus `K^{-B}`.
The Poisson identity itself (trace-dual side) stays an explicit hypothesis. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Real Finset Oscillation Phase
open scoped Classical nonZeroDivisors ContDiff
set_option maxHeartbeats 1600000

theorem tt_axis_cast {l l' c c' : ℝ} {b : ℕ} (hl : l = l') (hc : c = c')
    (a : LocalAxis l c b) : ∃ a' : LocalAxis l' c' b, a'.p = a.p ∧ a'.f = a.f := by
  subst hl hc
  exact ⟨a,rfl,rfl⟩

theorem tt_flat_axis (b : ℕ) (σ : Bool) :
    ∃ a : LocalAxis 1 (axisCost b (ttCutoffAxis σ)) b,
      a.p = (fun _ => 0) ∧ a.f = ttCutoffAxis σ := by
  obtain ⟨hf,hc,_⟩ := tt_cutoff_axis σ
  have hw : wave (fun _ => (0:ℝ)) * ttCutoffAxis σ = ttCutoffAxis σ := by
    funext s
    simp [wave]
  have hcost : (∫ s, ‖iteratedDeriv b (ttCutoffAxis σ) s‖) ≤ cost b (ttCutoffAxis σ) := by
    unfold cost
    have h := single_le_sum (f := fun i => (b.choose i:ℝ) * i.factorial *
      ∫ s, ‖iteratedDeriv (b-i) (ttCutoffAxis σ) s‖)
      (fun i _ => mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ => norm_nonneg _))
      (mem_range.mpr (Nat.succ_pos b))
    simpa using h
  have h0 : 0 ≤ cost b (ttCutoffAxis σ) :=
    (MeasureTheory.integral_nonneg fun _ => norm_nonneg _).trans hcost
  refine ⟨{ p := fun _ => 0, f := ttCutoffAxis σ, compact := hc, smooth := hf,
            regular := fun s _ => contDiffAt_const, basic := le_max_left _ _,
            zero := fun h => absurd h (lt_irrefl _), last := ?_ },rfl,rfl⟩
  rw [hw,one_pow,mul_one]
  exact hcost.trans ((le_mul_of_one_le_right h0 (one_le_pow₀ (factor_ge b))).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

theorem tt_lattice_tsum {G : Type} [AddGroup G] (Λ : AddSubgroup G) (Y : Finset G) (g : G → ℂ)
    (hY : ∀ y ∈ Y, y ∈ Λ) (hg : ∀ y ∈ Λ, y ∉ Y → g y = 0) :
    ∑' w : Λ, g w.val = ∑ w ∈ Y, g w := by
  have h1 : ∑' w : Λ, g w.val = ∑' x, (Λ : Set G).indicator g x :=
    tsum_subtype (Λ : Set G) g
  have h2 : ∀ x ∉ Y, (Λ : Set G).indicator g x = 0 := by
    intro x hx
    by_cases hm : x ∈ Λ
    · rw [Set.indicator_of_mem (show x ∈ (Λ : Set G) from hm)]
      exact hg x hm hx
    · exact Set.indicator_of_not_mem (show x ∉ (Λ : Set G) from hm) g
  rw [h1,tsum_eq_sum h2]
  exact sum_congr rfl fun y hy => Set.indicator_of_mem (show y ∈ (Λ : Set G) from hY y hy) g

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J₀" => FractionalIdeal (𝓞 F)⁰ F

theorem tt_active_axis (A : Finset V) (k U W : V → ℝ) {Z : Finset F} {z h j : F} {v : V}
    (b : ℕ) (sg : Bool) (hv : v ∈ A) (hk : 0 ≤ k v) (hu : 0 < U v) (hw : 0 < W v)
    (hz : z ∈ ttStar Z h j) (hx : ∀ x ∈ Z, a₀ x v ∈ Set.Icc (U v) (2*U v))
    (hh : |a₀ h v| ≤ W v/4) :
    ∃ a : LocalAxis (max 1 (ttActualEll A k U W h j v)) (axisCost b (ttCutoffAxis true)) b,
      a.p = (fun s => (if sg then 1 else -1)*k v *
        diff phase (a₀ h v) (a₀ j v) (a₀ z v) (W v*s)) ∧
      a.f = ttCutoffAxis true := by
  obtain ⟨hf,hc,hs⟩ := tt_cutoff_axis true
  have h1 : (1:ℝ) ∈ Set.Icc (1/2:ℝ) 3 := by constructor <;> norm_num
  have ha := (tt_actual_rectangle hu hw hz hx hh h1).1
  have hy : ∀ s ∈ tsupport (ttCutoffAxis true), ∀ t ∈ Set.Icc (0:ℝ) 1,
      W v*s-t*a₀ h v ∈ Set.Icc (W v/4) (4*W v) := fun s h' =>
    (tt_actual_rectangle hu hw hz hx hh (by simpa [ttCutoffSign] using hs s h')).2
  have he : max 1 (scale ((if sg then 1 else -1)*k v) (a₀ h v) (a₀ j v) (U v) (W v)) =
      max 1 (ttActualEll A k U W h j v) := by
    rw [tt_scale_ell _ _ _ hu hw,show |(if sg then (1:ℝ) else -1)*k v| = k v by
      cases sg <;> simp [abs_of_nonneg hk]]
    simp [ttActualEll,hv]
  obtain ⟨a,hp,hf'⟩ := tt_axis_cast he rfl
    (uniformAxis ((if sg then 1 else -1)*k v) b hc hf hu hw ha hy)
  exact ⟨a,hp.trans rfl,hf'.trans rfl⟩

def ttPoissonPhase (act sg : V → Bool) (n : V → ℕ) (W : V → ℝ) (z h j : F) (v : V)
    (s : ℝ) : ℝ :=
  if act v then (if sg v then 1 else -1)*(2*(n v:ℝ)) *
    diff phase (a₀ h v) (a₀ j v) (a₀ z v) (W v*s) else 0

def ttPoissonKernel (act σ sg : V → Bool) (n : V → ℕ) (W : V → ℝ) (z h j : F)
    (x : V → ℝ) : ℂ :=
  ∏ v, wave (ttPoissonPhase act sg n W z h j v) (x v/W v) * ttCutoffAxis (σ v) (x v/W v)

def ttGlobalAngle (act sg : V → Bool) (n : V → ℕ) (x y : F) : ℝ :=
  ∑ v, ttLocalAngle (n v) (act v) (sg v) (|a₀ x v|/|a₀ y v|)

def ttActive (act : V → Bool) : Finset V := univ.filter (fun v => act v = true)

def ttBand (act : V → Bool) (n : V → ℕ) (U W : V → ℝ) (h j : F) (v : V) : ℝ :=
  max 1 (ttActualEll (ttActive act) (fun v => 2*(n v:ℝ)) U W h j v)

theorem tt_poisson_axes (act σ sg : V → Bool) (n : V → ℕ) (U W : V → ℝ)
    {Z : Finset F} {z h j : F} (b : ℕ)
    (hσ : ∀ v, act v = true → σ v = true) (hu : ∀ v, 0 < U v) (hw : ∀ v, 0 < W v)
    (hz : z ∈ ttStar Z h j)
    (hx : ∀ v, act v = true → ∀ x ∈ Z, a₀ x v ∈ Set.Icc (U v) (2*U v))
    (hh : ∀ v, act v = true → |a₀ h v| ≤ W v/4) :
    ∃ a : ∀ v, LocalAxis (ttBand act n U W h j v) (axisCost b (ttCutoffAxis (σ v))) b,
      packet a W = ttPoissonKernel act σ sg n W z h j := by
  have key (v : V) : ∃ a : LocalAxis (ttBand act n U W h j v)
      (axisCost b (ttCutoffAxis (σ v))) b,
      a.p = ttPoissonPhase act sg n W z h j v ∧ a.f = ttCutoffAxis (σ v) := by
    by_cases hv : act v = true
    · obtain ⟨a,hp,hf⟩ := tt_active_axis (ttActive act) (fun v => 2*(n v:ℝ)) U W b (sg v)
        (mem_filter.mpr ⟨mem_univ v,hv⟩) (by positivity) (hu v) (hw v) hz (hx v hv) (hh v hv)
      obtain ⟨a',hp',hf'⟩ := tt_axis_cast
        (rfl : max 1 (ttActualEll (ttActive act) (fun v => 2*(n v:ℝ)) U W h j v) =
          ttBand act n U W h j v)
        (show axisCost b (ttCutoffAxis true) = axisCost b (ttCutoffAxis (σ v)) by
          rw [hσ v hv]) a
      refine ⟨a',hp'.trans (hp.trans ?_),hf'.trans (hf.trans (by rw [hσ v hv]))⟩
      funext s
      simp [ttPoissonPhase,hv]
    · obtain ⟨a,hp,hf⟩ := tt_flat_axis b (σ v)
      have hl : (1:ℝ) = ttBand act n U W h j v := by
        simp [ttBand,ttActualEll,ttActive,hv]
      obtain ⟨a',hp',hf'⟩ := tt_axis_cast hl rfl a
      refine ⟨a',hp'.trans (hp.trans ?_),hf'.trans hf⟩
      funext s
      simp [ttPoissonPhase,hv]
  choose a hp hf using key
  refine ⟨a,?_⟩
  funext x
  simp only [packet,ttPoissonKernel,Pi.mul_apply,hp,hf]

theorem tt_poisson_kernel_eq (act σ sg : V → Bool) (n : V → ℕ) (W : V → ℝ)
    {Z : Finset F} {z h j : F} (w : F)
    (hσ : ∀ v, act v = true → σ v = true) (hw : ∀ v, 0 < W v)
    (hz : z ∈ ttStar Z h j) (hx : ∀ v, act v = true → ∀ x ∈ Z, 0 < a₀ x v)
    (hh : ∀ v, act v = true → |a₀ h v| ≤ W v/4) :
    ttPoissonKernel act σ sg n W z h j (a₀ w) =
      (ttOmega σ W (a₀ w):ℂ) * ttOsc (ttDoublePhase (ttGlobalAngle act sg n) h j z w) := by
  have hd : ttDoublePhase (ttGlobalAngle act sg n) h j z w =
      ∑ v, ttDoublePhase (fun x y => ttLocalAngle (n v) (act v) (sg v)
        (|a₀ x v|/|a₀ y v|)) h j z w := by
    simp only [ttDoublePhase,ttSkewPhase,ttGlobalAngle,sum_sub_distrib]
  rw [(tt_omega_bounds σ W (a₀ w)).2.2,hd,ttOsc,Complex.ofReal_sum,sum_mul,Complex.exp_sum,
    ← prod_mul_distrib,ttPoissonKernel]
  refine prod_congr rfl fun v _ => ?_
  by_cases hc : ttCutoffAxis (σ v) (a₀ w v/W v) = 0
  · rw [hc,mul_zero,zero_mul]
  rw [mul_comm]
  congr 1
  by_cases hv : act v = true
  · have hr := tt_cutoff_range (σ v) (a₀ w v/W v) (fun e => hc (by simp [ttCutoffAxis,e]))
    rw [hσ v hv] at hr
    have hy : W v/2 ≤ a₀ w v := by
      have h1 : (1/2:ℝ) ≤ a₀ w v/W v := by simpa [ttCutoffSign] using hr.1
      rw [le_div_iff₀ (hw v)] at h1
      linarith
    have ht := tt_actual_angle (n v) (sg v) (hw v) hz (hx v hv) (hh v hv) hy
    rw [hv,ht,wave,ttPoissonPhase,if_pos hv]
  · simp [wave,ttPoissonPhase,ttLocalAngle,hv,ttDoublePhase,ttSkewPhase]

theorem tt_qpois (I : J₀ˣ) : ∃ c : ℝ, 0 < c ∧
    ∀ (act σ sg : V → Bool) (n : V → ℕ) (U W : V → ℝ) (Z Y : Finset F) (z h j : F)
      (b : ℕ) (K τ B : ℝ),
    (∀ v, act v = true → σ v = true) → (∀ v, 0 < U v) → (∀ v, 0 < W v) →
    z ∈ ttStar Z h j →
    (∀ v, act v = true → ∀ x ∈ Z, a₀ x v ∈ Set.Icc (U v) (2*U v)) →
    (∀ v, act v = true → |a₀ h v| ≤ W v/4) →
    (∀ y, y ∈ Y ↔ y ∈ groupOf I.val ∧ ∀ v, |a₀ y v| ≤ 3*W v) →
    1 ≤ K → d+1 ≤ b → K^τ * (∏ v, ttBand act n U W h j v) ≤ ∏ v, W v →
    1 < c*K^(τ/2:ℝ) → B ≤ τ/(2*d) * b →
    HasSum (fun ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val) =>
      transform (ttPoissonKernel act σ sg n W z h j) (a₀ ξ.val)/(idealCov I:ℂ))
      (∑' w : groupOf I.val, ttPoissonKernel act σ sg n W z h j (a₀ w.val)) →
    let R := (∏ v, W v)/idealCov I
    let C := ∏ v, axisCost b (ttCutoffAxis (σ v))
    ‖∑ w ∈ Y, (ttOmega σ W (a₀ w):ℂ) *
        ttOsc (ttDoublePhase (ttGlobalAngle act sg n) h j z w)‖ ≤
      R*C/(∏ v, ttBand act n U W h j v) + 2*((4:ℝ)^d+1)*(R*C*K^(-B)) := by
  obtain ⟨c,hc,hp⟩ := ideal_poisson I
  refine ⟨c,hc,?_⟩
  intro act σ sg n U W Z Y z h j b K τ B hσ hu hw hz hx hh hY hk hb cap small order hsum
  obtain ⟨a,ha⟩ := tt_poisson_axes act σ sg n U W b hσ hu hw hz hx hh
  have hm := hp (Classical.arbitrary V) a W hk (fun v => axisCost_nonneg _ _) hw
    (fun v => le_max_left _ _) hb cap small order (by rw [ha]; exact hsum)
  simp only [ha] at hm
  have hpos : ∀ v, act v = true → ∀ x ∈ Z, 0 < a₀ x v := fun v hv x hx' =>
    (hu v).trans_le (hx v hv x hx').1
  have he : ∑' w : groupOf I.val, ttPoissonKernel act σ sg n W z h j (a₀ w.val) =
      ∑ w ∈ Y, (ttOmega σ W (a₀ w):ℂ) *
        ttOsc (ttDoublePhase (ttGlobalAngle act sg n) h j z w) := by
    rw [tsum_congr fun w : groupOf I.val =>
      tt_poisson_kernel_eq act σ sg n W w.val hσ hw hz hpos hh]
    refine tt_lattice_tsum (groupOf I.val) Y (fun w => (ttOmega σ W (a₀ w):ℂ) *
      ttOsc (ttDoublePhase (ttGlobalAngle act sg n) h j z w)) (fun y hy => ((hY y).mp hy).1) ?_
    intro y hi hn
    have h0 : ttOmega σ W (a₀ y) = 0 := Classical.byContradiction fun e =>
      hn ((hY y).mpr ⟨hi,fun v => (tt_omega_support σ W _ hw e v).2⟩)
    simp only [h0,Complex.ofReal_zero,zero_mul]
  rw [← he]
  exact hm

end QuadraticTwists.Hilbert.Hecke
