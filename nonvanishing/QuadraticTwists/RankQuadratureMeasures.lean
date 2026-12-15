import QuadraticTwists.RankQuadraturePrime

/-! # Uniform discrepancy of both moving measures in §21 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve Real Filter Topology Squarefree Finset ShortGaussian

def Atoms.Regular (A : ℕ → Atoms) (a : ℝ) : Prop :=
  (∀ k, (A k).On a) ∧ TendstoUniformlyOn (fun k => (A k).cdf) id atTop (Set.Icc 0 a)

theorem scale_le_T (I : Instance) : log (K I) ≤ T I :=
  Real.log_le_log (zero_lt_one.trans (weight_gt I)) (le_mul_of_one_le_right
    (zero_lt_one.trans (weight_gt I)).le (TraceError.conductor_ge I.D))

theorem band_le_T (I : Instance) : log (Y (K I)) ≤ rate (K I) * T I := by
  rw [Y,log_rpow (zero_lt_one.trans (weight_gt I))]
  exact mul_le_mul_of_nonneg_left (scale_le_T I) (exp_pos _).le

variable (J : ℕ → Instance) (P : Finset ℕ) (a : ℝ) {δ M : ℝ}
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    (hd : 0 ≤ δ) (hm : 0 < M) (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
include E hp hd hm hw hq

theorem common_regular : Atoms.Regular (fun k => commonAtoms (boxAt (J k) P a)) a := by
  refine ⟨fun k => common_on _ _ _,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨D,hD,hu⟩ := budget_growth J P hd hm hw hq
  have hf := moving_factor J P E hp hd hm hw hq
  obtain ⟨m,h₁,h₂⟩ := E
  let C := Harmonic.K (HarmonicBox.budget m)
  have hc : 0 < C := by
    have ht := zero_lt_one.trans_le (HarmonicBox.budget_ge h₁)
    unfold C Harmonic.K
    positivity
  filter_upwards [hu,hf,hw.eventually band_room,hw.eventually (log_budget hD (sqrt_pos.mpr hc)),
    hw.eventually (Y_top.eventually (eventually_ge_atTop 1)),hw.eventually (rate_zero.eventually_lt_const hε)]
    with k h hfac hr hl hy hε' t ht
  let A := boxAt (J k) P a
  have hb := budget_one (J k) P
  have hh := HarmonicBox.mertens_of_standard A hp h₁ h₂ hb
  have he := (HarmonicBox.estimate A hp hh (budget_bound _ _)).1
  have hn : 0 ≤ Harmonic.ℒ (budget (J k) P) := add_nonneg zero_le_one (log_nonneg hb)
  have hs := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) hn) (hl _ hb h) 2
  rw [mul_pow,sq_sqrt hc.le,← exp_nat_mul,Nat.cast_ofNat] at hs
  have huv := he _ (prefix_range (J k) P ht).1 (prefix_range (J k) P ht).2
  rw [log_exp] at huv
  have hcp : 0 < A.c := (exp_pos _).trans_le hfac
  have ht' := T_positive (J k)
  have hv : 0 < A.c * T (J k) := mul_pos hcp ht'
  rw [Real.dist_eq,abs_sub_comm,id_eq,common_prefix _ _ ht,div_sub' hv.ne',abs_div,abs_of_pos hv]
  refine lt_of_le_of_lt ((div_le_iff₀ hv).mpr ?_) hε'
  rw [show A.c * T (J k) * t = A.c * (t*T (J k)) by ring]
  refine huv.trans (hs.trans (hr.trans ?_))
  exact (mul_le_mul hfac (band_le_T (J k)) (log_nonneg hy) hcp.le).trans_eq (by change A.c * _ = _; ring)

omit hp in
theorem prime_regular : Atoms.Regular (fun k => primeAtoms (boxAt (J k) P a)) a := by
  refine ⟨fun k => prime_on _ _ _,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨D,hD,hu⟩ := budget_growth J P hd hm hw hq
  obtain ⟨m,h₁,_⟩ := E
  have hc : 0 < 2*m+2+16*Aggregate.Z := by
    have h₀ := h₁.1
    have hz := Aggregate.Z_nonneg
    positivity
  filter_upwards [hu,hw.eventually band_room,hw.eventually (log_budget hD hc),
    hw.eventually (rate_zero.eventually_lt_const hε),hw.eventually (B_top.eventually (eventually_ge_atTop 0)),
    hw.eventually (Y_top.eventually (eventually_ge_atTop 1))]
    with k h hr hl hε' hb hy t ht
  have hroot : 0 ≤ root (K (J k)) := by unfold root; positivity
  have he := Real.exp_le_exp.mpr (show root (K (J k)) ≤ 2*root (K (J k)) by linarith)
  have he' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hroot)
  rw [Real.dist_eq,abs_sub_comm,id_eq]
  refine lt_of_le_of_lt ((prime_discrepancy (J k) P h₁ ht).trans
    ((div_le_iff₀ (T_positive _)).mpr ?_)) hε'
  exact (hl _ (budget_one _ _) h).trans (he.trans (hr.trans
    ((mul_le_of_le_one_left (log_nonneg hy) he').trans (band_le_T (J k)))))

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
