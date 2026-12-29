import HilbertMollifierFirstError
import HilbertIdealMertensTrace

/-! §28, TeX lines 6514–6522 (the error statement at 6521–6522), with
(wt) at line 5463. The
total error of the first mollified moment for a general allowance:
the estimate (wt) with error `A K^(-3/2+e) (Nm)^(5/2+e)` and
coefficients of size `D K^e` give `O(K^(-3/2+2e) X^(3+e))` for every
cutoff `2 ≤ X ≤ K`. For the sharp coefficients and `X = K^θ` the error
tends to zero in the whole range `0 < θ < 1/2`, using only the ideal
count. The ideals are squarefree, prime to `S`, of norm at most `X`. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X K θ : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
set_option maxHeartbeats 650000

def generalWtHyp (S : Set I) (K e A B : ℝ) (s : Finset ι) (d f L : ι → ℝ) (a : ι → I → ℝ) :=
  ∀ m ∈ awayIdeals S K, |(∑ i ∈ s, d i * f i * (a i m * L i)) - B / √(N m:ℝ)| ≤
    A * K^(-3/2+e) * (N m:ℝ)^((5:ℝ)/2+e)

theorem weighted_wt_general (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (s : Finset ι) (d f L : ι → ℝ) (a : ι → I → ℝ)
    {A B κ C δ D e : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (he : 0 ≤ e)
    (hx : 2 ≤ X) (hk : X ≤ K) (hd : 0 < δ) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (tr : generalWtHyp S K e A B s d f L a)
    {x : I → ℝ} (hw : ∀ m ∈ eligible S X, |x m| ≤ D*K^e) :
    |(∑ i ∈ s, d i * f i * ((∑ m ∈ eligible S X, x m * a i m / √(N m:ℝ)) * L i)) -
      B*(∑ m ∈ eligible S X, x m / (N m:ℝ))| ≤
      (|κ|+C)*D*A*K^(-3/2+2*e)*X^(3+e) := by
  have hX : 0 < X := by linarith
  have hp : 0 < K := by linarith
  have hv (m) (hm : m ∈ eligible S X) := (awayIdeals_mem m).mp (eligible_away hs hm)
  have hr (m) (hm : m ∈ eligible S X) : m ∈ awayIdeals S K :=
    (awayIdeals_mem _).mpr ⟨(hv m hm).1,(hv m hm).2.1.trans hk,(hv m hm).2.2⟩
  have hpos (m) (hm : m ∈ eligible S X) : 0 < (N m:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hv m hm).1)
  have ht' := wt_error s (fun i => d i * f i) L (eligible S X) x (fun m => (N m:ℝ)) a
    (A:=A*K^(-3/2+e)) (B:=B) (ε:=e) (by positivity) (by positivity : 0 ≤ D*K^e)
    he hpos (fun m hm => (hv m hm).2.1) hw (fun m hm => tr m (hr m hm))
  refine ht'.trans ((mul_le_mul_of_nonneg_right (eligible_linear S (by linarith : 1 ≤ X)
    hd hc hcount) (by positivity)).trans_eq ?_)
  have e1 : K^(-3/2+2*e) = K^e * K^(-3/2+e) := by
    rw [← rpow_add hp]
    congr 1
    ring
  have e2 : X^(3+e) = X * X^(2+e) := by
    rw [show (3+e:ℝ) = 1+(2+e) by ring,rpow_add hX,rpow_one]
  rw [e1,e2]
  ring

theorem sharp_first_general (hS : S.Finite) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (s : Finset ι) (d f L : ι → ℝ) (a : ι → I → ℝ)
    {A B κ C δ M e : ℝ} (hA : 0 ≤ A) (he : 0 < e) (hx : 2 ≤ X) (hk : X ≤ K)
    (hd : 0 < δ) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (tr : generalWtHyp S K e A B s d f L a) :
    |(∑ i ∈ s, d i * f i * sharpValue S X a L i) - B * idealHarmonic S X| ≤
      (|κ|+C)*coefficientConstant S hS M e*A*K^(-3/2+2*e)*X^(3+e) := by
  have h := weighted_wt_general hs s d f L a hA
    (show 0 ≤ coefficientConstant S hS M e from (exp_pos _).le) he.le hx hk hd hc hcount tr
    (x:=sharpIdealX S X) (fun m _ => sharpIdealX_epsilon hS he hx hk hm m)
  rw [idealHarmonic,← ideal_first_sharp]
  exact h

theorem sharp_first_decay (hS : S.Finite) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    {A B κ C δ : ℝ} (ht : 0 < θ) (ht' : θ < 1/2) (hA : 0 ≤ A)
    (hκ : 0 < κ) (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (s : ℝ → Finset ι) (d f L : ℝ → ι → ℝ) (a : ℝ → ι → I → ℝ)
    (tr : ∀ᶠ K : ℝ in atTop,
      generalWtHyp S K (1/2-θ) A B (s K) (d K) (f K) (L K) (a K)) :
    Tendsto (fun K : ℝ => (∑ i ∈ s K, d K i * f K i * sharpValue S (K^θ) (a K) (L K) i) -
      B * idealHarmonic S (K^θ)) atTop (nhds 0) := by
  obtain ⟨M,hm⟩ := ideal_mertens_of_count (F:=F) hκ hd hd' hc hcount
  have he : 0 < 1/2-θ := by linarith
  let G := (|κ|+C)*coefficientConstant S hS M (1/2-θ)*A
  have hpos : 0 < (1/2-θ)*(1-θ) := mul_pos he (by linarith)
  have hz := (tendsto_rpow_neg_atTop hpos).const_mul G
  rw [mul_zero] at hz
  apply squeeze_zero_norm' _ hz
  filter_upwards [tr,eventually_ge_atTop (1:ℝ),(tendsto_rpow_atTop ht).eventually
    (eventually_ge_atTop 2)] with K tr' hk hx
  have hk' : 0 < K := by linarith
  have hxk : K^θ ≤ K := by
    have := rpow_le_rpow_of_exponent_le hk (show θ ≤ 1 by linarith)
    rwa [rpow_one] at this
  have h := sharp_first_general hS hs (s K) (d K) (f K) (L K) (a K) hA he hx hxk hd hc
    hcount hm tr'
  rw [Real.norm_eq_abs]
  refine h.trans_eq ?_
  rw [← rpow_mul hk'.le,mul_assoc,← rpow_add hk']
  refine congrArg (fun t : ℝ => G * K^t) ?_
  ring

end QuadraticTwists.Hilbert.Hecke
