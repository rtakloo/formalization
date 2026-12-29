import HilbertMollifierHeckeBound

/-! §28, lines 6518–6528. Split ε into five equal parts, two for Nm,
two for the coefficients and one for the reciprocal sum. The argument
applies to the sharp and replacement coefficients through the same cap. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X K : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm

def reciprocalCost (κ C δ e : ℝ) := |κ| + C + C / δ + |κ| / e

theorem reciprocal_power (F : Type) [Field F] [NumberField F] {κ C δ e : ℝ}
    (he : 0 < e) (hx : 1 ≤ X) (hk : X ≤ K) (hd : 0 < δ) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ)) :
    reciprocalAway (F:=F) ∅ X ≤ reciprocalCost κ C δ e * K^e := by
  have ha := (abs_le.mp (reciprocal_ideal_bound (F:=F) ∅ hx hd hc
    (fun Y hy _ => hcount Y hy))).2
  have hp : 0 < K := by linarith
  have hb : 1 ≤ K^e := one_le_rpow (hx.trans hk) he.le
  have hl : log X ≤ K^e / e := by
    refine le_trans (log_le_log (by linarith) hk) ?_
    rw [le_div_iff₀ he,mul_comm,← log_rpow hp]
    linarith [log_le_sub_one_of_pos (rpow_pos_of_pos hp e)]
  have ht := mul_le_mul (le_abs_self κ) hl (log_nonneg hx) (abs_nonneg κ)
  have hu := le_mul_of_one_le_right (show 0 ≤ |κ| + C + C/δ by positivity) hb
  unfold reciprocalAway reciprocalCost
  rw [add_mul,div_mul_eq_mul_div,mul_div_assoc]
  linarith

def squareErrorCost (S : Set I) (hs : S.Finite) (κ C δ M ε : ℝ) :=
  divisorCost F (ε/5) * reciprocalCost κ C δ (ε/5) * coefficientConstant S hs M (ε/5)^2

theorem square_abs_epsilon (hs : S.Finite) {κ C δ M ε : ℝ}
    (he : 0 < ε) (hx : 2 ≤ X) (hk : X ≤ K) (hd : 0 < δ) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    {x : I → ℝ} (hw : ∀ a ∈ eligible S X, |x a| ≤ cap (normP (S:=S) (X:=X)))
    {m : I} (hm : m ≠ 0) (hr : (N m:ℝ) ≤ X^2) :
    squareAbsCoeff S X x m ≤ squareErrorCost S hs κ C δ M ε * K^ε / √(N m:ℝ) := by
  let e := ε/5
  have h : 0 < e := by unfold e; positivity
  have hk' : 0 < K := by linarith
  have hx' : 1 ≤ X := by linarith
  have hD : 0 ≤ coefficientConstant S hs M e * K^e := by unfold coefficientConstant; positivity
  have hb := square_abs_bound h hD (fun a ha => (hw a ha).trans (cap_epsilon hs h hx hk hp)) hm
  have ht : (N m:ℝ)^e ≤ (K^e)^2 := by
    rw [← rpow_mul_natCast hk'.le,mul_comm e (↑(2:ℕ) : ℝ),rpow_natCast_mul hk'.le]
    exact rpow_le_rpow (by positivity) (hr.trans (pow_le_pow_left₀ (by linarith) hk 2)) h.le
  have hv : 0 ≤ divisorCost F e := by
    unfold divisorCost lossBase
    exact pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hu : 0 ≤ reciprocalAway (F:=F) ∅ X := sum_nonneg fun _ _ => by positivity
  have hr' := reciprocal_power F h hx' hk hd hc hcount
  refine hb.trans ((mul_le_mul (mul_le_mul_of_nonneg_left ht hv)
    (mul_le_mul_of_nonneg_right hr' (by positivity)) (by positivity) (by positivity)).trans_eq ?_)
  have hpow : K^ε = (K^e)^5 := by
    rw [← rpow_mul_natCast hk'.le]
    congr 1
    unfold e
    norm_num
  rw [hpow]
  unfold squareErrorCost
  unfold e
  ring

theorem square_trace_absolute (hs : S.Finite) {κ C δ M ε : ℝ}
    (he : 0 < ε) (hx : 2 ≤ X) (hk : X ≤ K) (hd : 0 < δ) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (hp : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    {x : I → ℝ} (hw : ∀ a ∈ eligible S X, |x a| ≤ cap (normP (S:=S) (X:=X))) (E : I → ℝ) :
    (∑ a ∈ eligible S X, ∑ b ∈ eligible S X,
      ∑ d ∈ (eligible S X).filter (fun d => d ∣ a ∧ d ∣ b),
        |x a * x b / (√(N a:ℝ)*√(N b:ℝ))| * |E (factorOut d a * factorOut d b)|) ≤
    squareErrorCost S hs κ C δ M ε * K^ε *
      ∑ m ∈ (squareTriples S X).image (fun z => traceIndex (reducedPair z)), |E m| / √(N m:ℝ) := by
  rw [square_abs_regroup S X x (fun m => |E m|),mul_sum]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hm
  have ht (a : I) (ha : a ∈ eligible S X) : a ≠ 0 ∧ (N a:ℝ) ≤ X := by
    obtain ⟨u,hu,rfl⟩ := (product_iff a).mp ((eligible_iff a).mp ha)
    refine ⟨?_,by rwa [sf_norm]⟩
    unfold sf idealIndex
    exact prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ j.property.1
  obtain ⟨hr,heq⟩ := hecke_range _ _ ht z hz
  have hn : traceIndex (reducedPair z) ≠ 0 := by
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_product.mp (mem_filter.mp hz).1).1
    intro h
    rw [h,mul_zero] at heq
    exact mul_ne_zero (ht _ ha).1 (ht _ hb).1 heq.symm
  refine (mul_le_mul_of_nonneg_right
    (square_abs_epsilon hs he hx hk hd hc hcount hp hw hn hr) (abs_nonneg _)).trans_eq ?_
  ring

end QuadraticTwists.Hilbert.Hecke
