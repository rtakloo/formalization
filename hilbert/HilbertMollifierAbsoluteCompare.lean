import HilbertMollifierQuarterError
import HilbertIdealMertensTrace

/-! §28, TeX lines 6515–6530, with the pointwise regular bound (abstt)
of line 5468. The comparison remark after the quarter estimate: the
bound `|R(m)| ≤ D K^(-1/2) (Nm)^(1/2+e)` alone, summed against the
absolute square coefficients on the exact Hecke support, gives
`O(K^(-1/2+ε) X^2)`, which decays when `X = K^θ` and `θ < 1/4`.
The coefficients are the sharp ones or any replacement, and the ideals
remain prime to `S`. The prime sum bound is derived from the count. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter QuadraticTwists.Squarefree
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X K θ : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
set_option maxHeartbeats 650000

theorem absolute_prefix {κ C δ D e R : ℝ} {E : I → ℝ} (hD : 0 ≤ D) (hk : 0 < K)
    (he : 0 ≤ e) (hd : 0 < δ) (hc : 0 ≤ C) (hr : 1 ≤ R)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (h : ∀ m ∈ awayIdeals S R, |E m| ≤ D * K^(-(1/2):ℝ) * (N m:ℝ)^(1/2+e)) :
    ∑ m ∈ awayIdeals S R, |E m| / √(N m:ℝ) ≤
      (|κ|+C) * (D * K^(-(1/2):ℝ)) * R^(1+e) := by
  have hR : 0 < R := by linarith
  have hb : 0 ≤ D * K^(-(1/2):ℝ) := by positivity
  have sub : awayIdeals S R ⊆ awayIdeals (F:=F) ∅ R := by
    intro a ha
    obtain ⟨h1,h2,_⟩ := (awayIdeals_mem _).mp ha
    exact (awayIdeals_mem _).mpr ⟨h1,h2,fun p hp => hp.elim⟩
  have hcard : ((awayIdeals S R).card:ℝ) ≤ (|κ|+C) * R := by
    have h1 : ((awayIdeals S R).card:ℝ) ≤ ((awayIdeals (F:=F) ∅ R).card:ℝ) :=
      Nat.cast_le.mpr (card_le_card sub)
    have h2 := (abs_le.mp (count R hr)).2
    have h3 : R^(1-δ) ≤ R := by
      have := rpow_le_rpow_of_exponent_le hr (show 1-δ ≤ 1 by linarith)
      rwa [rpow_one] at this
    have h4 := mul_le_mul_of_nonneg_left h3 hc
    have h5 := mul_le_mul_of_nonneg_right (le_abs_self κ) hR.le
    linarith
  have term (m : I) (hm : m ∈ awayIdeals S R) :
      |E m| / √(N m:ℝ) ≤ D * K^(-(1/2):ℝ) * R^e := by
    obtain ⟨hn,hu,_⟩ := (awayIdeals_mem _).mp hm
    have hp : 1 ≤ (N m:ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hn)
    have hp' : 0 < (N m:ℝ) := by linarith
    have hs : 0 < √(N m:ℝ) := sqrt_pos.mpr hp'
    rw [div_le_iff₀ hs]
    refine (h m hm).trans ?_
    rw [rpow_add hp',← sqrt_eq_rpow]
    have hle : (N m:ℝ)^e ≤ R^e := rpow_le_rpow hp'.le hu he
    have := mul_le_mul_of_nonneg_left hle (mul_nonneg hb hs.le)
    linarith
  refine (sum_le_sum term).trans ?_
  rw [sum_const,nsmul_eq_mul,rpow_add hR,rpow_one]
  have hre : 0 ≤ D * K^(-(1/2):ℝ) * R^e := mul_nonneg hb (rpow_nonneg hR.le _)
  have := mul_le_mul_of_nonneg_right hcard hre
  linarith

theorem square_absolute_bound (hS : S.Finite) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    {κ C δ M D ε : ℝ} (he : 0 < ε) (hx : 2 ≤ X) (hk : X ≤ K)
    (hd : 0 < δ) (hc : 0 ≤ C) (hD : 0 ≤ D)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    {x E : I → ℝ} (hw : ∀ a ∈ eligible S X, |x a| ≤ cap (normP (S:=S) (X:=X)))
    (h : ∀ m ∈ awayIdeals S (X^2), |E m| ≤ D * K^(-(1/2):ℝ) * (N m:ℝ)^(1/2+ε/4)) :
    |squareTraceError S X x E| ≤
      squareErrorCost S hS κ C δ M (ε/2) * (|κ|+C) * D * K^(-1/2+ε) * X^2 := by
  have hk' : 0 < K := by linarith
  have hX : 0 ≤ X := by linarith
  have hb := square_trace_absolute hS (half_pos he) hx hk hd hc count hp hw E
  have hn : 0 ≤ squareErrorCost S hS κ C δ M (ε/2) := by
    unfold squareErrorCost divisorCost lossBase reciprocalCost coefficientConstant
    positivity
  have ha : 0 ≤ K^(ε/2) := rpow_nonneg hk'.le _
  have hpre := absolute_prefix (S:=S) (K:=K) (E:=E) hD hk' (show 0 ≤ ε/4 by positivity) hd hc
    (show 1 ≤ X^2 by nlinarith) count h
  have hpow : (X^2)^(1+ε/4) ≤ X^2 * K^(ε/2) := by
    rw [rpow_add (by nlinarith : 0 < X^2),rpow_one]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg X)
    refine (rpow_le_rpow (sq_nonneg X) (pow_le_pow_left₀ hX hk 2) (by positivity)).trans_eq ?_
    rw [← rpow_natCast,← rpow_mul hk'.le]
    congr 1
    push_cast
    ring
  have hexp : K^(ε/2) * K^(-(1/2):ℝ) * K^(ε/2) = K^(-1/2+ε) := by
    rw [← rpow_add hk',← rpow_add hk']
    congr 1
    ring
  have hq : 0 ≤ (|κ|+C) * (D * K^(-(1/2):ℝ)) := by positivity
  refine le_trans ?_ (hb.trans ((mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (square_away (X:=X) hs)
      (fun _ _ _ => by positivity)).trans
        (hpre.trans (mul_le_mul_of_nonneg_left hpow hq))) (mul_nonneg hn ha)).trans_eq ?_))
  · unfold squareTraceError
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
    rw [abs_mul]
  · rw [← hexp]
    ring

theorem square_absolute_decay (hS : S.Finite) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    {κ C δ D ε : ℝ} (he : 0 < ε) (ht : 0 < θ) (hl : 2*θ + ε < 1/2)
    (hκ : 0 < κ) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C) (hD : 0 ≤ D)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (x E : ℝ → I → ℝ)
    (hw : ∀ᶠ K : ℝ in atTop, x K = sharpIdealX S (K^θ) ∨
      ∃ z, x K = replacedIdealX S (K^θ) z ∧
        ∀ a ∈ eligible S (K^θ), |z a| ≤ (N a:ℝ) / Nat.card (𝓞 F ⧸ a)ˣ)
    (h : ∀ᶠ K : ℝ in atTop, ∀ m ∈ awayIdeals S ((K^θ)^2),
      |E K m| ≤ D * K^(-(1/2):ℝ) * (N m:ℝ)^(1/2+ε/4)) :
    Tendsto (fun K : ℝ => squareTraceError S (K^θ) (x K) (E K)) atTop (nhds 0) := by
  obtain ⟨M,hp⟩ := ideal_mertens_of_count (F:=F) hκ hd hd' hc count
  let A := squareErrorCost S hS κ C δ M (ε/2) * (|κ|+C) * D
  have hm := (tendsto_rpow_neg_atTop (show 0 < 1/2-ε-2*θ by linarith)).const_mul A
  rw [mul_zero] at hm
  apply squeeze_zero_norm' _ hm
  filter_upwards [hw,h,eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop ht).eventually
    (eventually_ge_atTop 2)] with K hw' h' hk hx
  have hk' : 0 < K := by linarith
  have hxk : K^θ ≤ K := by
    have := rpow_le_rpow_of_exponent_le hk (show θ ≤ 1 by linarith)
    rwa [rpow_one] at this
  have hsq : (K^θ)^2 = K^(2*θ) := by
    rw [← rpow_mul_natCast hk'.le]
    congr 1
    push_cast
    ring
  rw [Real.norm_eq_abs,show -(1/2-ε-2*θ) = (-1/2+ε)+2*θ by ring,rpow_add hk',← hsq,← mul_assoc]
  refine square_absolute_bound hS hs he hx hxk hd hc hD count hp ?_ h'
  intro a ha
  rcases hw' with heq|⟨z,heq,hz⟩
  · rw [heq]; exact sharp_square_cap _
  · rw [heq]; exact replacement_cap hz ha

theorem square_absolute_quarter (hS : S.Finite) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    {κ C δ : ℝ} (ht : 0 < θ) (hl : θ < 1/4)
    (hκ : 0 < κ) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (x E : ℝ → I → ℝ)
    (hw : ∀ᶠ K : ℝ in atTop, x K = sharpIdealX S (K^θ) ∨
      ∃ z, x K = replacedIdealX S (K^θ) z ∧
        ∀ a ∈ eligible S (K^θ), |z a| ≤ (N a:ℝ) / Nat.card (𝓞 F ⧸ a)ˣ)
    (h : ∀ e : ℝ, 0 < e → ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ K : ℝ in atTop,
      ∀ m ∈ awayIdeals S ((K^θ)^2), |E K m| ≤ D * K^(-(1/2):ℝ) * (N m:ℝ)^(1/2+e)) :
    Tendsto (fun K : ℝ => squareTraceError S (K^θ) (x K) (E K)) atTop (nhds 0) := by
  have he : 0 < 1/4-θ := by linarith
  obtain ⟨D,hD,hE⟩ := h ((1/4-θ)/4) (by positivity)
  exact square_absolute_decay hS hs he ht (by linarith) hκ hd hd' hc hD count x E hw hE

end QuadraticTwists.Hilbert.Hecke
