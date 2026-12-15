import QuadraticTwists.SmallProductWalk
import QuadraticTwists.SmallProductError
import QuadraticTwists.LinearWick
import QuadraticTwists.NormalizerGrowth

/-! # Theorem 20.3. Normalization costs for the signed comparison -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Filter Topology Real Finset TraceError Joint Joint.ShortGaussian

theorem log_over_normalizer (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) {a : ℝ} (ha : 0 < a)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, log (K (J k)) / (box (J k) P a).normalizer ≤
      C * (1+B (K (J k))) := by
  have hb : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ 1*K (J k)^(1:ℝ) := by
    simp only [one_mul]
    exact subpower (fun k => Nat.cast_pos.mpr (J k).D.positive) (fun k => weight_gt (J k))
      hq zero_lt_one
  have hr := (normalizers J P E hp zero_le_one zero_lt_one ha hw hb).1
  obtain ⟨A,hA,hP⟩ := E
  have hC : 0 < HarmonicBox.budget A := zero_lt_one.trans_le (HarmonicBox.budget_ge hA)
  obtain ⟨T,hT,ht⟩ := budget_growth J P zero_le_one zero_lt_one hw hb
  let C := (1/a+1)*(HarmonicBox.budget A * exp 4)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [ht,hr.eventually (ge_mem_nhds (lt_add_one (1/a))),
    (B_top.comp hw).eventually (eventually_ge_atTop (log T-1))] with k hk hrk hl
  let V := box (J k) P a
  let u := Sieve.budget (J k) P
  let L := HarmonicBox.budget A * exp 4 * Harmonic.ℒ u
  have hu : 1 ≤ u := budget_one (J k) P
  have hlog := log_pos (weight_gt (J k))
  have hL : 0 < L := by
    have hv : 0 < Harmonic.ℒ u := add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hu)
    unfold L
    positivity
  have hm' := HarmonicBox.mertens_of_standard V hp hA hP hu
  have hd := (HarmonicBox.estimate V hp hm' (budget_bound _ _)).2
  have h₁ : 1 ≤ V.c * L := (div_le_iff₀ hL).mp hd
  have h₂ : Harmonic.ℒ u ≤ 2*(1+B (K (J k))) := by
    have h := log_le_log (zero_lt_one.trans_le hu) hk
    rw [log_mul hT.ne' hlog.ne'] at h
    change log T - 1 ≤ B (K (J k)) at hl
    change 1 + log u ≤ _
    unfold B at *
    linarith
  have hn := V.normalizer_pos (valid _ _ ha)
  calc
    _ ≤ V.c * L * (log (K (J k)) / V.normalizer) :=
      le_mul_of_one_le_left (div_nonneg hlog.le hn.le) h₁
    _ = V.sizeRatio * L := by change _ = V.c * log (K (J k)) / V.normalizer * L; ring
    _ ≤ (1/a+1) * L := mul_le_mul_of_nonneg_right hrk hL.le
    _ = C * Harmonic.ℒ u := by unfold C L; ring
    _ ≤ C * (2*(1+B (K (J k)))) := mul_le_mul_of_nonneg_left h₂ hc.le
    _ = _ := by ring

theorem ambient_mass (I : Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) {a : ℝ} (ha : 0 < a)
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let A : Box := ⟨I,P,k n ^ a⟩
      prefixMass A.support A.X ≤ C * log (k n) ∧
      layer A.support A.X (A.X/(Y (k n))^d) ≤ C * log (Y (k n)) := by
  obtain ⟨M,hm,hprod⟩ := E
  let e := Harmonic.K (HarmonicBox.budget M) *
    (1+log (log (3*(∏ q ∈ forbidden I P, (q:ℝ)))))^2
  let c := ∏ p ∈ forbidden I P, (1-1/(p:ℝ))
  let C := |c| *(a+d) + 2*|e|+1
  refine ⟨C,by unfold C; positivity,?_⟩
  have ht := (rate_zero.comp hk).mul_const (d:ℝ)
  rw [zero_mul] at ht
  filter_upwards [hk.eventually (eventually_gt_atTop 1),ht.eventually_lt_const ha,
    (tendsto_log_atTop.comp hk).eventually (eventually_ge_atTop 1),
    ((tendsto_log_atTop.comp Y_top).comp hk).eventually (eventually_ge_atTop 1)]
    with n hn ht' hl hy
  let A : Box := ⟨I,P,k n ^ a⟩
  have hs : PrimeSum.Harmonic A e := (HarmonicBox.estimate_exact A hp hm hprod).1
  have hx : 1 ≤ A.X := one_le_rpow hn.le ha.le
  have hy' : 1 ≤ Y (k n) := one_le_rpow hn.le (exp_pos _).le
  have hpos := zero_lt_one.trans_le hy'
  have hY : Y (k n)^d ≤ A.X := by
    rw [Y,← Real.rpow_mul_natCast (zero_lt_one.trans hn).le]
    exact Real.rpow_le_rpow_of_exponent_le hn.le ht'.le
  have hX := hs A.X hx le_rfl
  have hZ := hs _ ((one_le_div (pow_pos hpos d)).mpr hY)
    (div_le_self (zero_le_one.trans hx) (one_le_pow₀ hy'))
  have he : A.c = c := rfl
  have he' : log A.X = a * log (k n) := log_rpow (zero_lt_one.trans hn) _
  rw [he,he'] at hX
  rw [he,log_div (zero_lt_one.trans_le hx).ne' (pow_pos hpos d).ne',log_pow,he'] at hZ
  change 1 ≤ log (k n) at hl
  change 1 ≤ log (Y (k n)) at hy
  let H := fun z => prefixMass A.support z
  change |H A.X - _| ≤ e at hX
  change |H (A.X/Y (k n)^d) - _| ≤ e at hZ
  change H A.X ≤ C * log (k n) ∧ H A.X - H (A.X/Y (k n)^d) ≤ C * log (Y (k n))
  obtain ⟨_,h₁⟩ := abs_le.mp hX
  obtain ⟨h₂,_⟩ := abs_le.mp hZ
  constructor
  · have hc : c*a + |e| ≤ C := by
      unfold C
      nlinarith [le_abs_self c,abs_nonneg c,Nat.cast_nonneg (α:=ℝ) d,abs_nonneg e]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hl))
    nlinarith [le_abs_self e,abs_nonneg e]
  have hc : c*d + 2*|e| ≤ C := by
    unfold C
    nlinarith [le_abs_self c,abs_nonneg c,Nat.cast_nonneg (α:=ℝ) d]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hy))
  nlinarith [le_abs_self e,abs_nonneg e]

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
