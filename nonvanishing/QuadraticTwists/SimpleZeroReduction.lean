import QuadraticTwists.SimpleZeroMixed
import QuadraticTwists.MovingRatio

/-! §21.1. Reduction of mixed harmonic limits to the differentiated
aggregate estimate and the local coefficients of the diagonal. No
convergence of local character values or conductor exponents is used. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Real Typical ShortGaussian

variable (J : ℕ → Instance) (P : Finset ℕ)
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ m a : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)

include E hp hd hm hw hq

theorem denominator :
    ∀ᶠ k in atTop, 0 < factor (J k) P ∧ 1 ≤ denom (J k) P := by
  filter_upwards [moving_factor J P E hp hd hm hw hq,
    (B_top.comp hw).eventually (eventually_ge_atTop 1)] with k hf hb
  let I := J k
  have hl := log_pos (weight_gt I)
  have hT : log (K I) ≤ T I := log_le_log (zero_lt_one.trans (weight_gt I))
    (le_mul_of_one_le_right (zero_lt_one.trans (weight_gt I)).le (conductor_ge I.D))
  have h : 0 < factor I P := (exp_pos _).trans_le hf
  have hx : exp (root (K I)) ≤ log (K I) :=
    (exp_le_exp.mpr (rpow_le_self_of_one_le (show 1 ≤ B (K I) from hb)
      (by norm_num : (1/4:ℝ) ≤ 1))).trans_eq (exp_log hl)
  refine ⟨h,?_⟩
  have hv : 1 = exp (-root (K I))*exp (root (K I)) := by rw [← exp_add,neg_add_cancel,exp_zero]
  exact hv.trans_le (mul_le_mul
    (hf.trans (show factor I P ≤ 2*factor I P by linarith)) (hx.trans hT)
    (exp_pos _).le (by positivity))

def diagPiece (I : Instance) (P : Finset ℕ) (a : ℝ) (w v : ℝ → ℝ)
    (s : ℕ) (A : ℕ → ℝ) :=
  let B := boxAt I P a
  pairTerm B (profileOf B w) (profileOf B v) s A / (denom I P)^2

theorem mixed_modes (H : SecondStart.Hecke)
    (ha : 0 < a) (ha' : a < Residue.length δ)
    (U V : Stat J) (w v : ℝ → ℝ) (hw' : ContinuousOn w (Set.Icc 0 1))
    (hv' : ContinuousOn v (Set.Icc 0 1)) (A : ℕ → ℕ → ℝ)
    (hE : TraceBound J (fun k r => tracePair (J k) (U k) (V k) r - A k r))
    {c : ℝ} {C : ℕ → ℝ} (hC : Tendsto C atTop (𝓝 c))
    (hA : ∀ s, LocalIndex P s → Tendsto (fun k => diagPiece (J k) P a w v s (A k) -
      cq (J k).D * alpha (J k).D s * tau s * C k / factor (J k) P) atTop (𝓝 0)) :
    Modes J P (fun k i => (U k i * M (J k) P a w i) * (V k i * M (J k) P a v i)) c := by
  intro r hr
  obtain ⟨S,γ,G,_,hS,hγ,he,hc⟩ := local_expansion P hp hr H
  let F : ℝ := 1 + ∑ s ∈ S, (s:ℝ)
  have hF : 1 ≤ F := le_add_of_nonneg_right (by positivity)
  have hs (s : ℕ) (h : s ∈ S) : 0 < s ∧ (s:ℝ) ≤ F :=
    ⟨(hS _ h).1,(single_le_sum (f := fun n : ℕ => (n:ℝ)) (fun _ _ => by positivity) h).trans
      (le_add_of_nonneg_left zero_le_one)⟩
  have hu := profile_insertion J P hd hm ha ha' hF hw hq _ hE S (fun k => γ (J k))
    hs (fun k => hγ (J k)) w v hw' hv'
  have hd₀ := denominator J P E hp hd hm hw hq
  have hb : ∀ᶠ k in atTop, |((denom (J k) P)^2)⁻¹| ≤ 1 := by
    filter_upwards [hd₀] with k hk
    rw [abs_inv,abs_of_nonneg (sq_nonneg _)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hk.2)
  have ht := bounded_mul_zero hb hu
  have ha₀ := tendsto_finset_sum S fun s h => bounded_mul_zero
    (Eventually.of_forall fun k => hγ (J k) s) (hA s (hS s h))
  have hlim : Tendsto (fun k => if r = 1 then C k else 0) atTop
      (𝓝 (if r = 1 then c else 0)) := by
    by_cases hr' : r = 1
    · simpa [hr'] using hC
    simp only [if_neg hr']
    exact tendsto_const_nhds
  have h := (ha₀.add hlim).add ht
  simp only [sum_const_zero,zero_add,add_zero] at h
  apply h.congr'
  filter_upwards [hd₀] with k hk
  rw [mixed_expansion (J k) P a H (U k) (V k) w v r S (γ (J k)) hS (he (J k)),
    pair_split _ _ _ _ _ (tracePair (J k) (U k) (V k)) (A k),add_div]
  refine congrArg₂ (· + ·) ?_ (by ring)
  simp only [diagPiece,mul_sub,sum_sub_distrib,← mul_div_assoc,← sum_div]
  have hh : (∑ s ∈ S, γ (J k) s * (cq (J k).D * alpha (J k).D s * tau s * C k)) =
      (if r = 1 then factor (J k) P else 0) * C k := by
    rw [← hc (J k),mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [hh]
  split <;> field_simp [hk.1.ne']

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
