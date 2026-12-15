import QuadraticTwists.SaddleMellin
import QuadraticTwists.DiffTraceShift

/-! # Common density for the differentiated saddle weights of §21 -/
noncomputable section
namespace QuadraticTwists.DiffTrace.RankSaddle
open Arithmetic Arithmetic.MellinBounds Arithmetic.SmoothMellin Arithmetic.Functional
open SaddleSum SaddleMellin Real MeasureTheory Poisson
open scoped ComplexConjugate

variable (J : Instance) (T : ℝ) (b c : ℕ)

theorem vertical_real (a : ℝ) (j : ℕ) (u : ℝ) :
    ((vertical J T b a j u).re:ℂ) = vertical J T b a j u := by
  apply Complex.conj_eq_iff_re.mp
  rw [vertical,← integral_conj]
  have hl (t : ℝ) : conj (line a t) = line a (-t) := by simp [line]
  have hg (z : ℂ) : conj (g z) = g (conj z) := by simp [g,← Complex.exp_conj,map_ofNat]
  have hc (t : ℝ) : conj (scaled J a j u t) = scaled J a j u (-t) := by
    simp only [scaled,raw,map_mul,map_pow,map_neg,hg,MellinBounds.factor_conj,
      ← Complex.exp_conj,hl,Complex.conj_ofReal]
  have hm (z : ℂ) : conj (modifier T b z) = modifier T b (conj z) := by
    simp [modifier]
  simp_rw [twisted,map_mul,hm,hl,hc]
  exact integral_neg_eq_self (twisted J T b a j u) _

variable {K ν h : ℝ} {u Q Z : ℕ} {p : Triple} {χ ψ : Primitive}

def mult (h : ℝ) (r : ℝ × ℝ) :=
  modifier T b (line h r.1) * modifier T c (line h r.2)

def both (J L : Instance) (ν : ℝ) (u Q Z : ℕ) (p : Triple) (h : ℝ) (r : ℝ × ℝ) :=
  separated J L ν u Q Z p h r * mult T b c h r


theorem both_eq (J L : Instance) (hn : 0 < ν) (hq : 0 < Q) (hp : Candidate Z p)
    (hu : 0 < u) (h : ℝ) (r : ℝ × ℝ) :
    both T b c J L ν u Q Z p h r =
      twisted J T b h 0 (log (u * mStar ν Q Z p)) r.1 *
      twisted L T c h 0 (log (nStar ν Q Z p)) r.2 := by
  rw [both,separated_eq J L hn hq hp hu,mult,twisted,twisted]
  ring

def values (J L : Instance) (ν : ℝ) (u Q Z : ℕ) (p : Triple) : ℂ :=
  ((weighted J T b 2 (u * mStar ν Q Z p) * weighted L T c 2 (nStar ν Q Z p) : ℝ) : ℂ)

def principal (J L : Instance) (K : ℝ) (i : Period Q χ) (j : Period Q ψ) (u v : ℕ) :=
  let Z := Q^2*v
  sum i j v (candidates Z)
    (fun t => principalTerm (K-1) Q Z t (values T b c J L (K-1) u Q Z t))

theorem sep (J L : Instance) (hn : 0 < ν) (hq : 0 < Q) (hp : Candidate Z p)
    (hu : 0 < u) (hh : 0 < h) (hs : GaussianShift) :
    values T b c J L ν u Q Z p = ∫ r, both T b c J L ν u Q Z p h r := by
  have hj := move_line J hs T b hh.ne' (add_pos (ell_pos J) hh)
  have hl := move_line L hs T c hh.ne' (add_pos (ell_pos L) hh)
  simp only [if_neg (not_lt.mpr hh.le),sub_zero] at hj hl
  rw [Measure.volume_eq_prod,funext (both_eq T b c J L hn hq hp hu h),integral_prod_mul,
    values,congrFun hj _,congrFun hl _,Complex.ofReal_mul,weighted,weighted,vertical_real,vertical_real]
  rfl


variable (ht : 1 ≤ T) (hT : log K ≤ T)
include ht hT

theorem both_int (J L : Instance) (hn : 0 < K-1) (hq : 0 < Q) (hp : Candidate Z p)
    (hu : 0 < u) (hk : 1 < log K) :
    Integrable (both T b c J L (K-1) u Q Z p (1/log K)) := by
  have hh := one_div_pos.mpr (zero_lt_one.trans hk)
  have ha : 1/T ≤ |1/log K| := by
    rw [abs_of_pos hh]
    exact one_div_le_one_div_of_le (zero_lt_one.trans hk) hT
  rw [Measure.volume_eq_prod,funext (both_eq T b c J L hn hq hp hu _)]
  exact (twisted_int J ht ha (add_pos (ell_pos J) hh) b 0 _).mul_prod
    (twisted_int L ht ha (add_pos (ell_pos L) hh) c 0 _)

def den (J L : Instance) (K : ℝ) (Q : ℕ) (r : ℝ × ℝ) :=
  scalarDensity J L K Q r * mult T b c (1/log K) r

theorem split_main (J L : Instance) (hk : 1 < log K) (hn : 0 < K-1)
    (i : Period Q χ) (j : Period Q ψ) (hu : 0 < u) (v : ℕ) (H : GaussianShift) :
    Integrable (fun r => den T b c J L K Q r * freeSum K i j u v r) ∧
    principal T b c J L K i j u v =
      ∫ r, den T b c J L K Q r * freeSum K i j u v r := by
  have hh := one_div_pos.mpr (zero_lt_one.trans hk)
  let Z := Q^2*v
  let f := fun p r => bare K i j v p * both T b c J L (K-1) u Q Z p (1/log K) r
  have hi (p) (hp : p ∈ candidates Z) : Integrable (f p) :=
    (both_int T b c ht hT J L hn (period_pos i) (mem_candidates.mp hp) hu hk).const_mul _
  have he (r : ℝ × ℝ) : den T b c J L K Q r * freeSum K i j u v r =
      ∑ p ∈ candidates Z, f p r := by
    rw [freeSum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by
      dsimp only [f,Z]
      rw [mul_left_comm,den,mul_right_comm _ (mult ..),exact_factorization,both]
  simp_rw [he]
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  unfold principal sum
  apply Finset.sum_congr rfl
  intro p hp
  have hw := sep T b c J L hn (period_pos i) (mem_candidates.mp hp) hu hh H
  dsimp only [f,bare,Z]
  rw [integral_const_mul,hw]
  unfold principalTerm leading
  ring

theorem bound (J L : Instance) (hk : 1 < log K) (h₁ : ell J ≤ K-1)
    (h₂ : ell L ≤ K-1) (hq : J.D.q ≤ Q) (hq' : L.D.q ≤ Q)
    (f : ℝ × ℝ → ℂ) {X : ℝ} (hX : 0 ≤ X) (hf : ∀ r, ‖f r‖ ≤ X) :
    ‖∫ r, den T b c J L K Q r * f r‖ ≤
      constant * (1+log (log K))^2 * (cap b * cap c * X) := by
  have ha : 1/T ≤ |1/log K| := le_trans
    (one_div_le_one_div_of_le (zero_lt_one.trans hk) hT) (le_abs_self _)
  simp only [den,mul_assoc (scalarDensity ..)]
  refine cost_transfer J L hk h₁ h₂ hq hq' (fun r => mult T b c (1/log K) r * f r) (mul_nonneg
    (mul_nonneg (cap_nonneg _) (cap_nonneg _)) hX) ?_
  intro r
  rw [norm_mul,mult,norm_mul]
  exact mul_le_mul (mul_le_mul (line_modifier ht ha _ _) (line_modifier ht ha _ _)
    (norm_nonneg _) (cap_nonneg _)) (hf _) (norm_nonneg _)
    (mul_nonneg (cap_nonneg _) (cap_nonneg _))

theorem transfer (J L : Instance) (hk : 1 < log K) (h₁ : ell J ≤ K-1)
    (h₂ : ell L ≤ K-1) (hq : J.D.q ≤ Q) (hq' : L.D.q ≤ Q)
    (i : Period Q χ) (j : Period Q ψ) (H : GaussianShift)
    {ι : Type*} (S : Finset ι) (U V : ι → ℕ) (β : ι → ℂ)
    (hu : ∀ m ∈ S, 0 < U m) {X : ℝ} (hX : 0 ≤ X)
    (hb : ∀ r : ℝ × ℝ, ‖∑ m ∈ S, β m * freeSum K i j (U m) (V m) r‖ ≤ X) :
    ‖∑ m ∈ S, β m * principal T b c J L K i j (U m) (V m)‖ ≤
      constant * (1+log (log K))^2 * (cap b * cap c * X) := by
  have hn := (ell_pos J).trans_le h₁
  have hm (m : ι) (h : m ∈ S) := split_main T b c ht hT J L hk hn i j (hu m h) (V m) H
  refine le_trans (le_of_eq (congrArg norm ?_)) (bound T b c ht hT J L hk h₁ h₂ hq hq' _ hX hb)
  simp only [Finset.mul_sum]
  have hi (m : ι) (h : m ∈ S) : Integrable (fun r =>
      den T b c J L K Q r * (β m * freeSum K i j (U m) (V m) r)) := by
    simp_rw [mul_left_comm _ (β m)]
    exact (hm m h).1.const_mul (β m)
  rw [integral_finset_sum S hi]
  refine Finset.sum_congr rfl fun m h => ?_
  simp_rw [mul_left_comm _ (β m),integral_const_mul,(hm m h).2]

theorem uniform (J L : Instance) (hk : 1 < log K) (h₁ : ell J ≤ K-1)
    (h₂ : ell L ≤ K-1) (hq : J.D.q ≤ Q) (hq' : L.D.q ≤ Q)
    (i : Period Q χ) (j : Period Q ψ) (H : GaussianShift)
    {ι : Type*} (S : Finset ι) (U V : ι → ℕ) (β : ι → ℂ)
    (hu : ∀ m ∈ S, 0 < U m) (hz : ∀ m ∈ S, ((Q^2*V m:ℕ):ℝ) ≤ K)
    {X : ℝ} (hX : 0 ≤ X)
    (hb : ∀ (f g : ℕ → ℕ → ℂ) (γ : ι → ℂ),
      (∀ a b, ‖f a b‖ ≤ 1) → (∀ c d, ‖g c d‖ ≤ 1) → (∀ m ∈ S, ‖γ m‖ ≤ ‖β m‖) →
      ‖∑ m ∈ S, γ m * contract K i j (V m) f g‖ ≤ X) :
    ‖∑ m ∈ S, β m * principal T b c J L K i j (U m) (V m)‖ ≤
      constant * (1+log (log K))^2 * (cap b * cap c * X) := by
  apply transfer T b c ht hT J L hk h₁ h₂ hq hq' i j H S U V β hu hX
  intro r
  let γ := fun m => β m * insertFactor K r (U m)
  have hg (m : ι) (h : m ∈ S) : ‖γ m‖ ≤ ‖β m‖ := by
    dsimp only [γ]
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (inserted_bound (hu m h) (one_div_pos.mpr (zero_lt_one.trans hk)) _)
  refine le_trans (le_of_eq (congrArg norm ?_))
    (hb (Xfamily K r) (Yfamily K r) γ (fun _ _ => clip_bound _) (fun _ _ => clip_bound _) hg)
  refine Finset.sum_congr rfl fun m h => ?_
  rw [contract_eq hk i j (hu m h) (hz m h) r,← mul_assoc]

end QuadraticTwists.DiffTrace.RankSaddle
