import HilbertMollifierMobiusDivisor
import HilbertMollifierFirstGeneral

/-! §28, TeX lines 6512–6522 and 6532–6534. The first moment for the
replacements `|z'_d| ≤ |z_d|`: the main term is
`B ∑ μ(d) z'_d / N d`, of absolute value at most `|B| H_S(X)`, and the
total error from (wt) is `O(K^(-3/2+2e) X^(3+e))`, tending to zero for
`X = K^θ`, `θ < 1/2`. The ideals are squarefree, prime to `S`, of norm
at most `X`; the replacement is constrained only on that support. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter QuadraticTwists.Squarefree
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X K θ : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
set_option maxHeartbeats 900000

theorem replaced_main_bound {z : I → ℝ}
    (hz : ∀ J ∈ eligible S X, |z J| ≤ (N J:ℝ) / Nat.card (𝓞 F ⧸ J)ˣ) :
    |∑ J ∈ eligible S X, mob (bits (S:=S) (X:=X) J) * z J / (N J:ℝ)| ≤
      idealHarmonic S X := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  unfold idealHarmonic
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J hJ => ?_)
  have hb := hz J hJ
  obtain ⟨d,hd,rfl⟩ := (product_iff J).mp ((eligible_iff J).mp hJ)
  have hN : 0 < (N (sf d):ℝ) := by
    rw [sf_norm]
    exact prod_pos fun j _ => by split <;> linarith [hp j]
  have hm : |mob (bits (S:=S) (X:=X) (sf d))| = 1 := by
    rw [mob,Finset.abs_prod]
    exact prod_eq_one fun j _ => by split <;> norm_num
  rw [abs_div,abs_mul,hm,one_mul,abs_of_pos hN]
  refine (div_le_div_of_nonneg_right hb hN.le).trans_eq ?_
  rw [div_div,mul_comm,← div_div,div_self hN.ne']

theorem replaced_first_general (hS : S.Finite) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (s : Finset ι) (d f L : ι → ℝ) (a : ι → I → ℝ)
    {A B κ C δ M e : ℝ} (hA : 0 ≤ A) (he : 0 < e) (hx : 2 ≤ X) (hk : X ≤ K)
    (hd : 0 < δ) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (hmert : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    {z : I → ℝ} (hz : ∀ J ∈ eligible S X, |z J| ≤ (N J:ℝ) / Nat.card (𝓞 F ⧸ J)ˣ)
    (tr : generalWtHyp S K e A B s d f L a) :
    |(∑ i ∈ s, d i * f i *
        ((∑ m ∈ eligible S X, replacedIdealX S X z m * a i m / √(N m:ℝ)) * L i)) -
      B * ∑ J ∈ eligible S X, mob (bits (S:=S) (X:=X) J) * z J / (N J:ℝ)| ≤
      (|κ|+C)*coefficientConstant S hS M e*A*K^(-3/2+2*e)*X^(3+e) := by
  rw [← replaced_first_sum]
  exact weighted_wt_general hs s d f L a hA
    (show 0 ≤ coefficientConstant S hS M e from (exp_pos _).le) he.le hx hk hd hc hcount tr
    (x:=replacedIdealX S X z)
    (fun m hm => replacedIdealX_epsilon hS he hx hk hmert hz hm)

theorem replaced_first_bound (hS : S.Finite) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (s : Finset ι) (d f L : ι → ℝ) (a : ι → I → ℝ)
    {A B κ C δ M e : ℝ} (hA : 0 ≤ A) (he : 0 < e) (hx : 2 ≤ X) (hk : X ≤ K)
    (hd : 0 < δ) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (hmert : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    {z : I → ℝ} (hz : ∀ J ∈ eligible S X, |z J| ≤ (N J:ℝ) / Nat.card (𝓞 F ⧸ J)ˣ)
    (tr : generalWtHyp S K e A B s d f L a) :
    |∑ i ∈ s, d i * f i *
        ((∑ m ∈ eligible S X, replacedIdealX S X z m * a i m / √(N m:ℝ)) * L i)| ≤
      |B| * idealHarmonic S X +
        (|κ|+C)*coefficientConstant S hS M e*A*K^(-3/2+2*e)*X^(3+e) := by
  have h1 := replaced_first_general hS hs s d f L a hA he hx hk hd hc hcount hmert hz tr
  have h2 := mul_le_mul_of_nonneg_left (replaced_main_bound hz) (abs_nonneg B)
  rw [← abs_mul] at h2
  have h3 := abs_sub_abs_le_abs_sub
    (∑ i ∈ s, d i * f i *
      ((∑ m ∈ eligible S X, replacedIdealX S X z m * a i m / √(N m:ℝ)) * L i))
    (B * ∑ J ∈ eligible S X, mob (bits (S:=S) (X:=X) J) * z J / (N J:ℝ))
  linarith

theorem replaced_first_decay (hS : S.Finite) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    {A B κ C δ : ℝ} (ht : 0 < θ) (ht' : θ < 1/2) (hA : 0 ≤ A)
    (hκ : 0 < κ) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (s : ℝ → Finset ι) (d f L : ℝ → ι → ℝ) (a : ℝ → ι → I → ℝ) (z : ℝ → I → ℝ)
    (hz : ∀ᶠ K : ℝ in atTop, ∀ J ∈ eligible S (K^θ),
      |z K J| ≤ (N J:ℝ) / Nat.card (𝓞 F ⧸ J)ˣ)
    (tr : ∀ᶠ K : ℝ in atTop,
      generalWtHyp S K (1/2-θ) A B (s K) (d K) (f K) (L K) (a K)) :
    Tendsto (fun K : ℝ => (∑ i ∈ s K, d K i * f K i *
        ((∑ m ∈ eligible S (K^θ),
          replacedIdealX S (K^θ) (z K) m * a K i m / √(N m:ℝ)) * L K i)) -
      B * ∑ J ∈ eligible S (K^θ),
        mob (bits (S:=S) (X:=K^θ) J) * z K J / (N J:ℝ)) atTop (nhds 0) := by
  obtain ⟨M,hm⟩ := ideal_mertens_of_count (F:=F) hκ hd hd' hc hcount
  have he : 0 < 1/2-θ := by linarith
  let G := (|κ|+C)*coefficientConstant S hS M (1/2-θ)*A
  have hpos : 0 < (1/2-θ)*(1-θ) := mul_pos he (by linarith)
  have hz0 := (tendsto_rpow_neg_atTop hpos).const_mul G
  rw [mul_zero] at hz0
  apply squeeze_zero_norm' _ hz0
  filter_upwards [tr,hz,eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop ht).eventually
    (eventually_ge_atTop 2)] with K tr' hz' hk hx
  have hk' : 0 < K := by linarith
  have hxk : K^θ ≤ K := by
    have := rpow_le_rpow_of_exponent_le hk (show θ ≤ 1 by linarith)
    rwa [rpow_one] at this
  have h := replaced_first_general hS hs (s K) (d K) (f K) (L K) (a K) hA he hx hxk hd hc
    hcount hm hz' tr'
  rw [Real.norm_eq_abs]
  refine h.trans_eq ?_
  rw [← rpow_mul hk'.le,mul_assoc,← rpow_add hk']
  refine congrArg (fun t : ℝ => G * K^t) ?_
  ring

end QuadraticTwists.Hilbert.Hecke
