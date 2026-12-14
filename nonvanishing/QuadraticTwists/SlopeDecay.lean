import QuadraticTwists.SlopeWalk

/-! # Decay of every fixed-degree logarithmic offset in §16 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Offset
open Finset Real Filter Topology Sieve TraceError ShortGaussian WalkTrace

variable (D E : Twist) (i j : ℕ)

theorem scalar_bound (A : Box) (hx : 1 ≤ A.X) (hy : Y (K A.J) ≤ A.X)
    (hf : forbidden A.J A.P = A.P) (hb : 1 ≤ B (K A.J)) :
    |WalkTrace.scalar A D E i j (WalkTrace.slope A.J)| ≤
      cost (supportSet A.P (K A.J)) (i+j) ^ (i+j) / A.normalizer := by
  let S := supportSet A.P (K A.J)
  have hs : S ⊆ A.support := by
    rw [Box.support,hf]
    exact sdiff_subset_sdiff (filter_subset_filter _ (range_mono
      (Nat.succ_le_succ (Nat.floor_mono hy)))) (Subset.refl _)
  have ha (U : Twist) (p : ℕ) (_ : p ∈ S) :
      |ShortGaussian.coeff U (K A.J) p| ≤ 1/√(p:ℝ) :=
    (scale_bound U _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr hb))
  have h := walk_bound hx hs (ha D) (ha E) i j
  have hc : |4 * cq A.J.D| ≤ 4 := by
    have hq : 0 < (A.J.D.q:ℝ) := by exact_mod_cast A.J.D.positive
    rw [cq,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by norm_num)
      ((div_le_one hq).mpr (by exact_mod_cast Nat.totient_le A.J.D.q))
  have hn := A.normalizer_pos hx
  have ht : 0 ≤ cost S (i+j) ^ (i+j) := by unfold cost; positivity
  simp only [WalkTrace.scalar,mainTerm,WalkTrace.form,sum_singleton,one_mul,abs_div,
    abs_of_pos (by positivity : (0:ℝ) < 4*A.normalizer*A.normalizer)]
  apply (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 4*A.normalizer*A.normalizer)).trans
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc hn.le) ht) (by positivity : 0 ≤ 4*A.normalizer*A.normalizer)).trans_eq
  unfold S
  field_simp
  ring

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ}

theorem cost_decay (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : 0 < a) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (d : ℕ) :
    Tendsto (fun k => cost (sets J P k) d ^ d / (box (J k) P a).normalizer) atTop (𝓝 0) := by
  have hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ ((J 0).D.q:ℝ)*K (J k)^(0:ℝ) := by
    filter_upwards with k
    rw [hd k,rpow_zero,mul_one]
  have hm : 0 < ((J 0).D.q:ℝ) := by exact_mod_cast (J 0).D.positive
  have hl := lower_normalizer_excluding J P H hp ha le_rfl hm
    (by norm_num : (0:ℝ) < 1/2) hw hq
  let t := fun k => B (K (J k))
  have ht : Tendsto t atTop atTop := B_top.comp hw
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d:ℝ)
    (1/2) (by norm_num)).comp ht
  let C := 768 * (2+(d:ℝ))
  have he : Tendsto (fun k => C^d * ((t k)^d * exp (-(1/2)*t k))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast,mul_zero] using h.const_mul (C^d)
  apply squeeze_zero' _ _ he
  · filter_upwards with k
    have hn := (box (J k) P a).normalizer_pos (valid _ _ ha)
    unfold cost
    positivity
  filter_upwards [hl,ht.eventually (eventually_ge_atTop 1),
    hw.eventually ((reciprocal_limit H P hp).eventually_lt_const (by norm_num : (1:ℝ)<2))]
    with k hk hb hr
  have hu : cost (sets J P k) d ≤ C * t k := by
    change (∑ p ∈ sets J P k, 1/(p:ℝ)) / t k < 2 at hr
    unfold cost C
    nlinarith [(div_lt_iff₀ (zero_lt_one.trans_le hb)).mp hr, Nat.cast_nonneg (α := ℝ) d]
  have hn := log_pos (weight_gt (J k))
  apply (div_le_div₀ (by unfold C; have := zero_lt_one.trans_le hb; positivity : 0 ≤ (C*t k)^d)
    (pow_le_pow_left₀ (by unfold cost; positivity) hu d) (by positivity) hk).trans_eq
  rw [rpow_def_of_pos hn,div_eq_mul_inv,← Real.exp_neg,mul_pow,mul_assoc]
  unfold t B
  rw [show -(log (log (K (J k))) * (1-1/2)) = -(1/2)*log (log (K (J k))) by ring]

theorem decay (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : 0 < a) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hf : ∀ k, forbidden (J k) P = P) :
    slopeDecay D E J P a := by
  intro l m
  apply squeeze_zero_norm' _ (cost_decay J P H hp ha hw hd (l+m))
  filter_upwards [LinearGaussian.short_lengths J hw ha 1,
    hw.eventually (B_top.eventually (eventually_ge_atTop 1))] with k hk hb
  rw [Real.norm_eq_abs]
  exact scalar_bound D E l m (box (J k) P a) (valid _ _ ha) hk.2.1 (hf k) hb

theorem stable_iff (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : 0 < a) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : ∀ k, (J k).D = (J 0).D) (hf : ∀ k, forbidden (J k) P = P) :
    Stable J J P a D E (fun k => squareMain (J k)) ↔ unitComparison D E J P a := by
  rw [stable_iff_unit D E J P H hp ha hw hd]
  exact ⟨And.left,fun h => ⟨h,fun _ => decay D E J P H hp ha hw hd hf⟩⟩

theorem comparisons_iff (U : ℕ → Pair) (H : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : 0 < a) (hw : Tendsto (fun k => K (first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (hf : ∀ k, forbidden (first (U k)) P = P) (hg : ∀ k, forbidden (second (U k)) P = P) :
    Comparisons U P a ↔
      unitComparison (U 0).D₁ (U 0).D₂ (Joint.left U) P a ∧
      unitComparison (U 0).D₁ (U 0).D₂ (Joint.right U) P a ∧
      mixedUnit (U 0).D₁ (U 0).D₂ P U a := by
  have hx := stable_iff (U 0).D₁ (U 0).D₂ (Joint.left U) P H hp ha hw h₁ hf
  have hy := stable_iff (U 0).D₁ (U 0).D₂ (Joint.right U) P H hp ha hw h₂ hg
  have hm := mixed_stable_iff_unit (a := a) (U 0).D₁ (U 0).D₂ P U h₁ h₂
  exact ⟨fun h => ⟨hx.mp h.xx,hy.mp h.ww,hm.mp h.xw⟩,
    fun ⟨x,y,z⟩ => ⟨hx.mpr x,hy.mpr y,hm.mpr z⟩⟩

end QuadraticTwists.Arithmetic.Joint.Offset
