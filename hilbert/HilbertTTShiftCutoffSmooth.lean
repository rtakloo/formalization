import HilbertTTBoxCounting
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! §27 lines 6331–6334, 6364–6382. Use one plateau bump on the
normalized coordinate and its reflection. The second Cauchy weight
is real, and the normalized Poisson factors are complex. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation MeasureTheory
open scoped Classical nonZeroDivisors ContDiff
set_option maxHeartbeats 1500000

def ttPlateau : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

def ttCutoffSign (b : Bool) (s : ℝ) := if b then s else -s

def ttCutoffReal (b : Bool) (s : ℝ) : ℝ := ttPlateau (ttCutoffSign b s)

def ttCutoffAxis (b : Bool) (s : ℝ) : ℂ := ttCutoffReal b s

theorem tt_cutoff_one (b : Bool) (s : ℝ) (hs : ttCutoffSign b s ∈ Set.Icc (1:ℝ) 2) :
    ttCutoffReal b s = 1 := by
  apply ttPlateau.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
  change -(1/2:ℝ) ≤ _ ∧ _ ≤ 1/2
  constructor <;> linarith [hs.1,hs.2]

theorem tt_cutoff_range (b : Bool) (s : ℝ) (hs : ttCutoffReal b s ≠ 0) :
    ttCutoffSign b s ∈ Set.Icc (1/2:ℝ) 3 := by
  have h : dist (ttCutoffSign b s) (3/2:ℝ) < 1 := by
    exact lt_of_not_ge (fun he => hs (ttPlateau.zero_of_le_dist he))
  rw [Real.dist_eq,abs_lt] at h
  constructor <;> linarith

theorem tt_cutoff_real_smooth (b : Bool) : ContDiff ℝ ∞ (ttCutoffReal b) := by
  have h : ContDiff ℝ ∞ (ttCutoffSign b) := by
    unfold ttCutoffSign; cases b <;> simp
    · exact contDiff_id.neg
    · exact contDiff_id
  exact ttPlateau.contDiff.comp h

theorem tt_cutoff_axis (b : Bool) :
    ContDiff ℝ ∞ (ttCutoffAxis b) ∧ HasCompactSupport (ttCutoffAxis b) ∧
    ∀ s ∈ tsupport (ttCutoffAxis b), ttCutoffSign b s ∈ Set.Icc (1/2:ℝ) 3 := by
  have hs : Function.support (ttCutoffAxis b) ⊆ ttCutoffSign b ⁻¹' Set.Icc (1/2:ℝ) 3 := by
    intro s h
    apply tt_cutoff_range
    exact fun e => h (by simp [ttCutoffAxis,e])
  have hc : Continuous (ttCutoffSign b) := by unfold ttCutoffSign; cases b <;> simp <;> fun_prop
  refine ⟨Complex.ofRealCLM.contDiff.comp (tt_cutoff_real_smooth b),?_,
    fun _ h => closure_minimal hs (isClosed_Icc.preimage hc) h⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(-3:ℝ)) (b:=3))
  intro s h
  have h' : ttCutoffSign b s ∈ Set.Icc (1/2:ℝ) 3 := hs h
  cases b <;> simp only [ttCutoffSign,Bool.false_eq_true,if_false,if_true,Set.mem_Icc] at h' ⊢ <;>
    constructor <;> linarith

theorem tt_cutoff_derivatives (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : Bool,
      (∀ s, ‖iteratedDeriv n (ttCutoffAxis b) s‖ ≤ C) ∧
      Integrable (iteratedDeriv n (ttCutoffAxis b)) ∧
      (∫ s, ‖iteratedDeriv n (ttCutoffAxis b) s‖) ≤ C := by
  have aux (b : Bool) : ∃ C : ℝ, 0 < C ∧
      (∀ s, ‖iteratedDeriv n (ttCutoffAxis b) s‖ ≤ C) ∧
      Integrable (iteratedDeriv n (ttCutoffAxis b)) ∧
      (∫ s, ‖iteratedDeriv n (ttCutoffAxis b) s‖) ≤ C := by
    obtain ⟨hd,hc,_⟩ := tt_cutoff_axis b
    have hk : HasCompactSupport (iteratedDeriv n (ttCutoffAxis b)) := by
      induction n with
      | zero => simpa
      | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
    have ht := (contDiff_infty.mp hd n).continuous_iteratedDeriv n le_rfl
    obtain ⟨M,hM⟩ := (show IsCompact (tsupport _) from hk).exists_bound_of_continuousOn ht.continuousOn
    let Z := ∫ s, ‖iteratedDeriv n (ttCutoffAxis b) s‖
    refine ⟨max 1 (max M Z),zero_lt_one.trans_le (le_max_left _ _),?_,
      ht.integrable_of_hasCompactSupport hk,(le_max_right _ _).trans (le_max_right _ _)⟩
    intro s
    by_cases hs : iteratedDeriv n (ttCutoffAxis b) s = 0
    · rw [hs,norm_zero]
      exact zero_le_one.trans (le_max_left _ _)
    exact (hM s (subset_closure hs)).trans ((le_max_left _ _).trans (le_max_right _ _))
  choose C hp hb using aux
  refine ⟨max (C true) (C false),(hp _).trans_le (le_max_left _ _),?_⟩
  intro b
  have h : C b ≤ max (C true) (C false) := by cases b; exact le_max_right _ _; exact le_max_left _ _
  exact ⟨fun s => ((hb b).1 s).trans h,(hb b).2.1,(hb b).2.2.trans h⟩

variable {ι : Type} [Fintype ι]

def ttOmega (b : ι → Bool) (W x : ι → ℝ) := ∏ v, ttCutoffReal (b v) (x v/W v)

theorem tt_omega_bounds (b : ι → Bool) (W x : ι → ℝ) :
    0 ≤ ttOmega b W x ∧ ttOmega b W x ≤ 1 ∧
    (ttOmega b W x : ℂ) = ∏ v, ttCutoffAxis (b v) (x v/W v) := by
  refine ⟨prod_nonneg fun _ _ => ttPlateau.nonneg,?_,?_⟩
  · exact prod_le_one (fun _ _ => ttPlateau.nonneg) (fun _ _ => ttPlateau.le_one)
  · simp [ttOmega,ttCutoffAxis]

theorem tt_cutoff_sign_div (b : Bool) (x w : ℝ) :
    ttCutoffSign b (x/w) = ttCutoffSign b x/w := by
  cases b <;> simp [ttCutoffSign,neg_div]

theorem tt_omega_one (b : ι → Bool) (W x : ι → ℝ) (hw : ∀ v, 0 < W v)
    (hx : ∀ v, W v ≤ |x v| ∧ |x v| ≤ 2*W v ∧ decide (0 < x v) = b v) :
    ttOmega b W x = 1 := by
  apply prod_eq_one
  intro v _
  obtain ⟨hl,hu,he⟩ := hx v
  have hs : ttCutoffSign (b v) (x v) = |x v| := by
    rw [← he]
    by_cases h : 0 < x v
    · simp [ttCutoffSign,h,abs_of_pos h]
    simp [ttCutoffSign,h,abs_of_nonpos (le_of_not_gt h)]
  apply tt_cutoff_one
  rw [tt_cutoff_sign_div,hs]
  exact ⟨(one_le_div (hw v)).mpr hl,(div_le_iff₀ (hw v)).mpr hu⟩

theorem tt_omega_support (b : ι → Bool) (W x : ι → ℝ) (hw : ∀ v, 0 < W v)
    (hx : ttOmega b W x ≠ 0) (v : ι) :
    ttCutoffSign (b v) (x v) ∈ Set.Icc (W v/2) (3*W v) ∧ |x v| ≤ 3*W v := by
  have hn : ttCutoffReal (b v) (x v/W v) ≠ 0 :=
    fun h => hx (prod_eq_zero (mem_univ v) h)
  have hr := tt_cutoff_range _ _ hn
  rw [tt_cutoff_sign_div,Set.mem_Icc,le_div_iff₀ (hw v),div_le_iff₀ (hw v)] at hr
  have he : |ttCutoffSign (b v) (x v)| = |x v| := by
    unfold ttCutoffSign
    split <;> simp
  refine ⟨⟨by linarith [hr.1],hr.2⟩,?_⟩
  rw [← he,abs_of_nonneg (by linarith [hr.1,hw v])]
  exact hr.2

theorem tt_omega_smooth (b : ι → Bool) (W : ι → ℝ) (hw : ∀ v, 0 < W v) :
    ContDiff ℝ ∞ (ttOmega b W) ∧ HasCompactSupport (ttOmega b W) := by
  constructor
  · unfold ttOmega
    apply contDiff_prod (f:=fun v (x : ι → ℝ) => ttCutoffReal (b v) (x v/W v))
    intro v _
    exact (tt_cutoff_real_smooth _).comp ((contDiff_apply ℝ ℝ v).div_const _)
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun v => isCompact_Icc (a:=-(3*W v)) (b:=3*W v))
    intro x hx v _
    exact abs_le.mp (tt_omega_support b W x hw hx v).2

theorem tt_omega_mass {α : Type} (b : ι → Bool) (W : ι → ℝ) (x : α → ι → ℝ)
    (s : Finset α) : (∑ y ∈ s, ttOmega b W (x y)) ≤ (s.card:ℝ) := by
  simpa using sum_le_sum (s:=s) (fun y _ => (tt_omega_bounds b W (x y)).2.1)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal

theorem tt_omega_lattice (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W : V → ℝ), (∀ v, 0 < W v) →
    ∃ Y : Finset F, (∀ y, y ∈ Y ↔ y ∈ groupOf I ∧ ∀ v, |a₀ y v| ≤ 3*W v) ∧
      (Y.card:ℝ) ≤ 1 + C*∏ v, W v ∧
      ∀ b : V → Bool, (∀ y ∈ groupOf I, y ∉ Y → ttOmega b W (a₀ y) = 0) ∧
      (∑ y ∈ Y, ttOmega b W (a₀ y)) ≤ 1 + C*∏ v, W v := by
  obtain ⟨C,hc,h⟩ := tt_lattice_symmetric I
  refine ⟨C*3^Fintype.card V,by positivity,?_⟩
  intro W hw
  obtain ⟨Y,hy,hb⟩ := h (fun v => 3*W v) (fun v => mul_nonneg (by norm_num) (hw v).le)
  rw [prod_mul_distrib,prod_const,card_univ,← mul_assoc] at hb
  refine ⟨Y,hy,hb,?_⟩
  intro b
  refine ⟨?_,(tt_omega_mass b W a₀ Y).trans hb⟩
  intro y hi hn
  exact Classical.byContradiction fun he =>
    hn ((hy y).mpr ⟨hi,fun v => (tt_omega_support b W _ hw he v).2⟩)

end QuadraticTwists.Hilbert.Hecke
