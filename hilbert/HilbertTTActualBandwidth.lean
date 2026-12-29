import HilbertUniformAxis
import HilbertTTShiftCS
import HilbertArchLattice
import HilbertTTLocalSeparation

/-! §27, lines 6375–6402. Bandwidths at the actual embedded shifts on the
four-corner intersection, with either sign of the active phase. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Real Finset Oscillation Phase
open scoped Classical
set_option maxHeartbeats 1400000

def ttEll (k h j U W : ℝ) :=
  k*√(min U W/max U W)*|h*j|/(min U W*U)

theorem tt_scale_ell (k h j : ℝ) {U W : ℝ} (hu : 0 < U) (hw : 0 < W) :
    scale k h j U W = ttEll |k| h j U W := by
  have hm : 0 < min U W := lt_min hu hw
  have he : min U W * max U W = U*W := by
    rcases le_total U W with l|l
    · rw [min_eq_left l,max_eq_right l]
    · rw [min_eq_right l,max_eq_left l,mul_comm]
  have hs : √(min U W/max U W) = min U W / (√U*√W) := by
    rw [show min U W/max U W = (min U W)^2/(U*W) by
      rw [← he]; have : 0 < max U W := hu.trans_le (le_max_left _ _)
      field_simp; rw [← he]; ring,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hm.le,Real.sqrt_mul hu.le]
  unfold scale ttEll
  rw [hs,abs_mul,abs_mul,abs_mul,abs_of_pos hw,abs_mul]
  rw [pow_succ (√U) 2,pow_succ (√W) 2,Real.sq_sqrt hu.le,Real.sq_sqrt hw.le]
  field_simp
  ring

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal

def ttActualEll (A : Finset V) (k U W : V → ℝ) (h j : F) (v : V) :=
  if v ∈ A then ttEll (k v) (a₀ h v) (a₀ j v) (U v) (W v) else 0

theorem tt_actual_product (A : Finset V) (k U W H J : V → ℝ) (h j : F)
    (hk : ∀ v, 0 ≤ k v) (hu : ∀ v, 0 < U v) (hw : ∀ v, 0 < W v)
    (hh : ∀ v, |a₀ h v| ≤ H v) (hj : ∀ v, |a₀ j v| ≤ J v) :
    (∏ v, max 1 (ttActualEll A k U W h j v)) ≤
    ∏ v ∈ A, max 1 (k v*√(min (U v) (W v)/max (U v) (W v))*(H v*J v)/
      (min (U v) (W v)*U v)) := by
  rw [← prod_subset (subset_univ A) (f:=fun v => max 1 (ttActualEll A k U W h j v))
    (fun v _ hv => by simp [ttActualEll,hv])]
  apply prod_le_prod (fun v _ => zero_le_one.trans (le_max_left _ _))
  intro v hv
  rw [ttActualEll,if_pos hv,ttEll,abs_mul]
  have hm := lt_min (hu v) (hw v)
  exact max_le_max le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul (hh v) (hj v) (abs_nonneg _)
      ((abs_nonneg _).trans (hh v))) (mul_nonneg (hk v) (sqrt_nonneg _)))
    (mul_pos hm (hu v)).le)

theorem tt_actual_rectangle {Z : Finset F} {z h j : F} {v : V} {U W s : ℝ}
    (hu : 0 < U) (hw : 0 < W) (hz : z ∈ ttStar Z h j)
    (hx : ∀ x ∈ Z, a₀ x v ∈ Set.Icc U (2*U)) (hh : |a₀ h v| ≤ W/4)
    (hs : s ∈ Set.Icc (1/2:ℝ) 3) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1,
      a₀ z v+t*a₀ h v+u*a₀ j v ∈ Set.Icc (U/4) (4*U)) ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, W*s-t*a₀ h v ∈ Set.Icc (W/4) (4*W)) := by
  obtain ⟨ha,hb,hc,hd⟩ := mem_filter.mp hz
  constructor
  · intro t ht u ht'
    have hm := rectangle (h:=a₀ h v) (j:=a₀ j v) ht ht' (hx z ha)
      (by simpa [arch] using hx _ hb) (by simpa [arch] using hx _ hc)
      (by rw [add_right_comm]; simpa [arch] using hx _ hd)
    constructor <;> linarith [hm.1,hm.2]
  · intro t ht
    have hm : |t*a₀ h v| ≤ W/4 := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hh
    constructor <;> nlinarith [(abs_le.mp hm).1,(abs_le.mp hm).2,hs.1,hs.2]

theorem tt_actual_derivatives (A : Finset V) (k U W : V → ℝ)
    {Z : Finset F} {z h j : F} {v : V} {s : ℝ} (b : Bool) (hv : v ∈ A)
    (hk : 0 < k v) (hu : 0 < U v) (hw : 0 < W v) (hz : z ∈ ttStar Z h j)
    (hx : ∀ x ∈ Z, a₀ x v ∈ Set.Icc (U v) (2*U v))
    (hh : |a₀ h v| ≤ W v/4) (hh0 : h ≠ 0) (hj0 : j ≠ 0)
    (hs : s ∈ Set.Icc (1/2:ℝ) 3) :
    let ℓ := ttActualEll A k U W h j v
    let ψ := fun t => (if b then 1 else -1)*k v *
      diff phase (a₀ h v) (a₀ j v) (a₀ z v) (W v*t)
    0 < ℓ ∧ deriv ψ s ≠ 0 ∧ ℓ/512 ≤ |deriv ψ s| ∧ |deriv ψ s| ≤ 8*ℓ ∧
    ∀ n : ℕ, ‖iteratedDeriv (n+1) ψ s‖ ≤ 64*ℓ*|weight n| *8^n := by
  intro ℓ ψ
  let K : ℝ := (if b then 1 else -1)*k v
  have he : scale K (a₀ h v) (a₀ j v) (U v) (W v) = ℓ := by
    rw [tt_scale_ell _ _ _ hu hw,show |K| = k v by
      cases b <;> simp [K,abs_of_pos hk]]
    simp [ℓ,ttActualEll,hv]
  have hp : 0 < ℓ := by
    have h1 : a₀ h v ≠ 0 := by simp [arch,hh0]
    have h2 : a₀ j v ≠ 0 := by simp [arch,hj0]
    unfold ℓ ttActualEll
    rw [if_pos hv]
    unfold ttEll
    have hm := lt_min hu hw
    have hM := hu.trans_le (le_max_left (U v) (W v))
    positivity
  obtain ⟨ha,hc⟩ := tt_actual_rectangle hu hw hz hx hh hs
  have hd := derivative_bounds K hu hw ha hc
  rw [he] at hd
  refine ⟨hp,abs_pos.mp ((by positivity : 0 < ℓ/512).trans_le hd.1),hd.1,hd.2,?_⟩
  intro n
  exact (uniform_phase K hu hw ha s hc n).trans_eq (by rw [he])

theorem tt_actual_angle {Z : Finset F} {z w h j : F} {v : V} {W : ℝ}
    (n : ℕ) (b : Bool) (hw : 0 < W) (hz : z ∈ ttStar Z h j)
    (hx : ∀ x ∈ Z, 0 < a₀ x v) (hh : |a₀ h v| ≤ W/4)
    (hy : W/2 ≤ a₀ w v) :
    ttDoublePhase (fun x y => ttLocalAngle n true b (|a₀ x v| / |a₀ y v|)) h j z w =
      (if b then 1 else -1)*(2*(n:ℝ)) *
      diff phase (a₀ h v) (a₀ j v) (a₀ z v) (W*(a₀ w v/W)) := by
  obtain ⟨ha,hb,hc,hd⟩ := mem_filter.mp hz
  have hp : 0 < a₀ (w-h) v := by
    have hp' : 0 < a₀ w v-a₀ h v := by linarith [(abs_le.mp hh).2]
    simpa [arch] using hp'
  simp only [ttDoublePhase,ttSkewPhase,ttLocalAngle,if_true,abs_of_pos (hx _ ha),
    abs_of_pos (hx _ hb),abs_of_pos (hx _ hc),abs_of_pos (hx _ hd),abs_of_pos hp,
    abs_of_pos (show 0 < a₀ w v by linarith),mul_div_cancel₀ _ hw.ne',diff,phase]
  simp only [arch,map_add,map_sub]
  rw [add_right_comm _ (InfinitePlace.embedding_of_isReal _ j)
    (InfinitePlace.embedding_of_isReal _ h)]
  ring

end QuadraticTwists.Hilbert.Hecke
