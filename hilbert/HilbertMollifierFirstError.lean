import HilbertMollifierCoefficientBound
import HilbertMollifierReciprocal

/-! §28, lines 6515–6522 and 6532. Apply the WT estimate on its actual
range with ε = 1/10, and use the same exponent for the coefficient bound.
The resulting power is at most -4/15 for θ ≤ 1/3. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X K θ : ℝ}
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm

theorem eligible_away (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime) :
    eligible S X ⊆ awayIdeals S X := by
  intro a ha
  obtain ⟨u,hu,rfl⟩ := (product_iff a).mp ((eligible_iff a).mp ha)
  refine (awayIdeals_mem _).mpr ⟨?_,by rwa [sf_norm],?_⟩
  · unfold sf idealIndex
    exact prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ j.property.1
  exact fun p hp => index_good _ p hp (hs p hp).1 (hs p hp).2

theorem eligible_linear (S : Set I) {κ C δ : ℝ} (hx : 1 ≤ X)
    (hd : 0 < δ) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ)) :
    ((eligible S X).card : ℝ) ≤ (|κ| + C)*X := by
  have hu : eligible S X ⊆ awayIdeals (F:=F) ∅ X := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := (product_iff a).mp ((eligible_iff a).mp ha)
    refine (awayIdeals_mem _).mpr ⟨?_,by rwa [sf_norm],by simp⟩
    unfold sf idealIndex
    exact prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ j.property.1
  have ht : X^(1-δ) ≤ X := by
    simpa using rpow_le_rpow_of_exponent_le hx (show 1-δ ≤ 1 by linarith)
  refine le_trans (Nat.cast_le.mpr (card_le_card hu)) ?_
  linarith [(abs_le.mp (hcount X hx)).2,mul_le_mul_of_nonneg_left ht hc,
    mul_le_mul_of_nonneg_right (le_abs_self κ) (zero_le_one.trans hx)]

def firstWtHyp (S : Set I) (K A B : ℝ) (s : Finset ι) (d f L : ι → ℝ) (a : ι → I → ℝ) :=
  ∀ m ∈ awayIdeals S K, |(∑ i ∈ s, d i * f i * (a i m * L i)) - B / √(N m:ℝ)| ≤
    A * K^((-7:ℝ)/5) * (N m:ℝ)^((13:ℝ)/5)

theorem weighted_wt_power (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (s : Finset ι) (d f L : ι → ℝ) (a : ι → I → ℝ)
    {A B κ C δ D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hk : 1 ≤ K) (ht : θ ≤ 1/3) (hx : 2 ≤ K^θ)
    (hd : 0 < δ) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (tr : firstWtHyp S K A B s d f L a)
    {x : I → ℝ} (hw : ∀ m ∈ eligible S (K^θ), |x m| ≤ D*K^((1:ℝ)/10)) :
    |(∑ i ∈ s, d i * f i * ((∑ m ∈ eligible S (K^θ), x m * a i m / √(N m:ℝ)) * L i)) -
      B*(∑ m ∈ eligible S (K^θ), x m / (N m:ℝ))| ≤
      (|κ|+C)*D*A*K^((-4:ℝ)/15) := by
  have hp := zero_lt_one.trans_le hk
  have hle : K^θ ≤ K := by
    simpa using rpow_le_rpow_of_exponent_le hk (show θ ≤ 1 by linarith)
  have hv (m) (hm : m ∈ eligible S (K^θ)) := (awayIdeals_mem m).mp (eligible_away hs hm)
  have hr (m) (hm : m ∈ eligible S (K^θ)) : m ∈ awayIdeals S K :=
    (awayIdeals_mem _).mpr ⟨(hv m hm).1,(hv m hm).2.1.trans hle,(hv m hm).2.2⟩
  have hpos (m) (hm : m ∈ eligible S (K^θ)) : 0 < (N m:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (hv m hm).1)
  have ht' := wt_error s (fun i => d i * f i) L (eligible S (K^θ)) x (fun m => (N m:ℝ)) a
    (A:=A*K^((-7:ℝ)/5)) (B:=B) (ε:=1/10) (by positivity) (by positivity : 0 ≤ D*K^((1:ℝ)/10))
    (by norm_num) hpos (fun m hm => (hv m hm).2.1) hw
    (fun m hm => by rw [show (5:ℝ)/2+1/10 = 13/5 by norm_num]; exact tr m (hr m hm))
  refine ht'.trans ((mul_le_mul_of_nonneg_right (eligible_linear S (by linarith : 1 ≤ K^θ)
    hd hc hcount) (by positivity)).trans ?_)
  have he : θ + 1/10 + (-7)/5 + θ*(2+1/10) ≤ -4/15 := by linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hk he) (show 0 ≤ (|κ|+C)*D*A by positivity))
  rw [rpow_add hp,rpow_add hp,rpow_add hp,rpow_mul hp.le]
  ring

theorem sharp_first_power (hS : S.Finite) (hs : ∀ p ∈ S, p ≠ ⊥ ∧ p.IsPrime)
    (s : Finset ι) (d f L : ι → ℝ) (a : ι → I → ℝ)
    {A B κ C δ M : ℝ} (hA : 0 ≤ A) (hk : 1 ≤ K) (ht : θ ≤ 1/3) (hx : 2 ≤ K^θ)
    (hd : 0 < δ) (hc : 0 ≤ C)
    (hcount : ∀ Y : ℝ, 1 ≤ Y →
      |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (tr : firstWtHyp S K A B s d f L a) :
    |(∑ i ∈ s, d i * f i * sharpValue S (K^θ) a L i) - B * idealHarmonic S (K^θ)| ≤
      (|κ|+C)*coefficientConstant S hS M (1/10)*A*K^((-4:ℝ)/15) := by
  have hle : K^θ ≤ K := by
    simpa using rpow_le_rpow_of_exponent_le hk (show θ ≤ 1 by linarith)
  have he := weighted_wt_power hs s d f L a hA
    (show 0 ≤ coefficientConstant S hS M (1/10) from (exp_pos _).le) hk ht hx hd hc hcount tr
    (x:=sharpIdealX S (K^θ)) (fun m _ => sharpIdealX_epsilon hS (by norm_num) hx hle hm m)
  rw [idealHarmonic,← ideal_first_sharp]
  exact he

theorem wt_power_decay (D : ℝ) :
    Tendsto (fun K : ℝ => D * K^((-4:ℝ)/15)) atTop (nhds 0) := by
  have ht := (tendsto_rpow_neg_atTop (show 0 < (4:ℝ)/15 by norm_num)).const_mul D
  rw [mul_zero] at ht
  simpa only [neg_div] using ht

end QuadraticTwists.Hilbert.Hecke
