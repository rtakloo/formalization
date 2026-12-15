import QuadraticTwists.SimpleZeroLinear

/-! §21.1. The first-mode estimate needs only four powers of saving
in the unmollified differentiated trace. The conductor and support
restrictions are proved at each fixed local Hecke index. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Filter Topology Finset Real Squarefree Typical HarmonicBox

def FirstBound (J : ℕ → Instance) (E : ℕ → ℕ → ℝ) :=
  ∀ η : ℝ, 0 < η → ∃ W : ℝ, 0 < W ∧ ∀ᶠ k in atTop, ∀ r : ℕ, 0 < r →
    ((J k).D.q:ℝ) * r ≤ K (J k)^(1-η) → |E k r| ≤ W*K (J k)^(-(4:ℝ))

theorem one_bound (B : Box) (hX : 1 ≤ B.X) {w : Divisor B.Place → ℝ}
    (hon : onBox B w) {s : ℕ} (hs : 0 < s) {E : ℕ → ℝ} {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ r : ℕ, 0 < r → (r:ℝ) ≤ s*B.X → |E r| ≤ L) :
    |oneTerm B w s E| ≤ B.X^3 * L := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (profile_cost B hX hon) hl)
  rw [sum_mul]
  refine sum_le_sum fun m _ => ?_
  rw [abs_mul]
  by_cases hz : Squarefree.coeff B.p w m = 0
  · simp [hz]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (FirstMoment.character _ _)).trans ?_
  apply h _ (Nat.mul_pos hs (ix_pos B m))
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (onBox_support B hon m hz) (Nat.cast_nonneg _)

theorem one_scale (B : Box) (w : Divisor B.Place → ℝ) (s : ℕ) (E : ℕ → ℝ)
    {C : ℝ} (hc : 0 < C) :
    oneTerm B w s E = C * oneTerm B (fun m => w m/C) s E := by
  simp only [oneTerm,Squarefree.coeff,applyTo,← mul_div_assoc,← sum_div,div_mul_eq_mul_div]
  field_simp

variable (J : ℕ → Instance) (P : Finset ℕ)
    (E : PrimeEstimates) (hp : ∀ p ∈ P, Nat.Prime p)
    {δ m a : ℝ} (hd : 0 ≤ δ) (hm : 0 < m)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)
    (ha : 0 < a) (ha' : a < Residue.length δ)

include hd hm hw hq ha ha'

theorem one_error (Z : ℕ → ℕ → ℝ) (hZ : FirstBound J Z)
    (w : ℝ → ℝ) (hw' : ContinuousOn w (Set.Icc 0 1)) {s : ℕ} (hs : 0 < s) :
    Tendsto (fun k => let B := boxAt (J k) P a
      oneTerm B (profileOf B w) s (Z k)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := profile_bound w hw'
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  obtain ⟨θ,η,_,_,hη,hfit⟩ := fits J hd hm ha ha' hs' hw hq
  obtain ⟨W,hW,h⟩ := hZ η hη
  have ht := (tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hw
  have ht' := ht.const_mul (C*W)
  rw [mul_zero] at ht'
  apply squeeze_zero_norm' _ ht'
  filter_upwards [hfit,h] with k hk he
  let B := boxAt (J k) P a
  have hX : 1 < B.X := one_lt_rpow ((weight_gt (J k)).trans_le
    (le_mul_of_one_le_right (zero_lt_one.trans (weight_gt _)).le (conductor_ge _))) ha
  have hK := zero_lt_one.trans (weight_gt (J k))
  have hq₀ := conductor_ge (J k).D
  have hL (r : ℕ) (hr : 0 < r) (hu : (r:ℝ) ≤ s*B.X) :
      |Z k r| ≤ W*K (J k)^(-(4:ℝ)) := by
    apply he r hr
    apply le_trans _ hk.2.2.2.2.2.1
    refine mul_le_mul (show ((J k).D.q:ℝ) ≤ ((J k).D.q:ℝ)^2 by nlinarith)
      (hu.trans (mul_le_mul_of_nonneg_left (show B.X ≤ B.X^2 by nlinarith)
        (Nat.cast_nonneg _))) (Nat.cast_nonneg _) (sq_nonneg _)
  change ‖oneTerm B (profileOf B w) s (Z k)‖ ≤ C * W * K (J k)^(-(1:ℝ))
  rw [one_scale _ _ _ _ hC,norm_mul,norm_eq_abs,abs_of_pos hC,norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (one_bound B hX.le (hc B hX) hs
    (by positivity) hL) hC.le).trans ?_
  have hx : B.X ≤ K (J k) := hk.2.2.1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_lt_one.trans hX).le hx 3) (by positivity)) hC.le).trans_eq ?_
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_neg hK.le,rpow_natCast,rpow_neg hK.le,rpow_one]
  field_simp
  ring

def firstPiece (I : Instance) (P : Finset ℕ) (a : ℝ) (w : ℝ → ℝ) (s : ℕ) (A : ℕ → ℝ) :=
  let B := boxAt I P a
  oneTerm B (profileOf B w) s A / denom I P

include E hp

theorem first_modes (H : SecondStart.Hecke)
    (U : Stat J) (w : ℝ → ℝ) (hw' : ContinuousOn w (Set.Icc 0 1)) (A : ℕ → ℕ → ℝ)
    (hE : FirstBound J (fun k r => traceSingle (J k) (U k) r - A k r))
    {c : ℝ} {C : ℕ → ℝ} (hC : Tendsto C atTop (𝓝 c))
    (hA : ∀ s, LocalIndex P s → Tendsto (fun k => firstPiece (J k) P a w s (A k) -
      alpha (J k).D s * C k) atTop (𝓝 0)) :
    Modes J P (fun k i => U k i * M (J k) P a w i) c := by
  intro r hr
  obtain ⟨S,γ,G,_,hS,hγ,he,hc⟩ := local_once P hp hr H
  have hb : ∀ᶠ k in atTop, |(denom (J k) P)⁻¹| ≤ 1 := by
    filter_upwards [denominator J P E hp hd hm hw hq] with k hk
    rw [abs_inv,abs_of_nonneg (zero_le_one.trans hk.2)]
    exact inv_le_one_of_one_le₀ hk.2
  have hx (s) (hs : s ∈ S) :
      Tendsto (fun k => firstPiece (J k) P a w s (traceSingle (J k) (U k)) -
        alpha (J k).D s * C k) atTop (𝓝 0) := by
    have h := one_error J P hd hm hw hq ha ha' _ hE w hw' (hS s hs).1
    have ht := ((bounded_mul_zero hb h).add (hA s (hS s hs)))
    rw [zero_add] at ht
    apply ht.congr
    intro k
    simp only [firstPiece,oneTerm,mul_sub,sum_sub_distrib]
    ring
  have ha₀ := tendsto_finset_sum S fun s h => bounded_mul_zero
    (Eventually.of_forall fun k => hγ (J k) s) (hx s h)
  have hlim : Tendsto (fun k => if r = 1 then C k else 0) atTop
      (𝓝 (if r = 1 then c else 0)) := by
    by_cases hr' : r = 1
    · simpa [hr'] using hC
    simp only [if_neg hr']
    exact tendsto_const_nhds
  have h := ha₀.add hlim
  simp only [sum_const_zero,zero_add] at h
  apply h.congr
  intro k
  rw [linear_expansion (J k) P a H (U k) w r S (γ (J k)) hS (he (J k))]
  simp only [firstPiece,mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul,hc]
  split <;> ring

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
