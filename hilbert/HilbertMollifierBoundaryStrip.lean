import HilbertHarmonicSmallValue
import QuadraticTwists.BoundaryForm

/-! §28 lines 6573–6592. The two cutoffs use a single divisor cube.
The harmonic error is independent of the width. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real QuadraticTwists.Squarefree
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {S : Set (Ideal (𝓞 F))} {X r : ℝ}
local notation "I" => Ideal (𝓞 F)
set_option maxHeartbeats 900000

def stripProfile (S : Set I) (X : ℝ) (g : ℝ → ℝ) (d : Divisor (Places S X)) :=
  cut normP X d - g (log (index normP d) / log X)

def stripIdealX (S : Set I) (X : ℝ) (g : ℝ → ℝ) (a : I) :=
  xValue normP (stripProfile S X g) (bits a)

theorem strip_mollifier (S : Set I) (K θ : ℝ) (g : ℝ → ℝ) (a : I → ℝ) :
    idealMollifier (cut (normP (S:=S) (X:=K^θ)) (K^θ)) a - sharpSmoothValue S K θ g a =
      ∑ m ∈ eligible S (K^θ), stripIdealX S (K^θ) g m * a m / √(Ideal.absNorm m:ℝ) := by
  unfold sharpSmoothValue idealMollifier
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  unfold stripIdealX xValue zValue stripProfile
  simp only [mul_sub,sum_sub_distrib,sub_mul,sub_div]

theorem strip_profile_bound (hx : 1 < X) (hr : 0 ≤ r) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ t → t ≤ 1-r → g t = 1)
    (hb : ∀ t, 0 ≤ t → 0 ≤ g t ∧ g t ≤ 1) (hz : ∀ t, 1 ≤ t → g t = 0)
    (d : Divisor (Places S X)) :
    |stripProfile S X g d| ≤ cut normP X d - cut normP (X^(1-r)) d := by
  have h1 : 1 ≤ index normP d := by
    have h0 : sf d ≠ 0 := prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.property.1
    rw [← sf_norm]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h0)
  have hu : X^(1-r) ≤ X := by
    simpa using rpow_le_rpow_of_exponent_le hx.le (show 1-r ≤ 1 by linarith)
  have ht := div_nonneg (log_nonneg h1) (log_pos hx).le
  unfold stripProfile cut
  by_cases h : index normP d ≤ X
  · rw [if_pos h]
    by_cases h' : index normP d ≤ X^(1-r)
    · have hl := log_le_log (zero_lt_one.trans_le h1) h'
      rw [log_rpow (zero_lt_one.trans hx)] at hl
      rw [if_pos h',hg _ ht ((div_le_iff₀ (log_pos hx)).mpr hl)]
      simp
    rw [if_neg h',sub_zero,abs_of_nonneg (sub_nonneg.mpr (hb _ ht).2)]
    exact sub_le_self _ (hb _ ht).1
  rw [if_neg h,if_neg (fun a => h (a.trans hu)),smooth_supported hx hz d (not_le.mp h)]
  simp

theorem strip_coeff_sum (w : Divisor (Places S X) → ℝ)
    (hw : ∀ d, X < index normP d → w d = 0) (f : I → ℝ) :
    (∑ a ∈ eligible S X, xValue normP w (bits a) * f a) =
      ∑ d, coeff normP w d * f (sf d) := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  unfold eligible
  rw [sum_image (fun _ _ _ _ h => sf_injective h),sum_filter]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : index normP d ≤ X
  · rw [if_pos h,bits_sf,coeff_mobius hp]
  rw [if_neg h,coeff_zero hp hw d (lt_of_not_ge h),zero_mul]

theorem strip_kernel_sum (w : Divisor (Places S X) → ℝ)
    (hw : ∀ d, X < index normP d → w d = 0)
    (G : I → I → ℝ) (A : Divisor (Places S X) → Divisor (Places S X) → ℝ)
    (hG : ∀ a ∈ eligible S X, ∀ b ∈ eligible S X, G a b = A (bits a) (bits b)) :
    (∑ a ∈ eligible S X, ∑ b ∈ eligible S X,
      xValue normP w (bits a) * xValue normP w (bits b) * G a b) =
    ∑ m, ∑ n, coeff normP w m * coeff normP w n * A m n := by
  calc
    _ = ∑ a ∈ eligible S X, xValue normP w (bits a) *
        ∑ b ∈ eligible S X, xValue normP w (bits b) * A (bits a) (bits b) := by
      refine sum_congr rfl fun a ha => ?_
      rw [mul_sum]
      exact sum_congr rfl fun b hb => by rw [mul_assoc,hG a ha b hb]
    _ = _ := by
      rw [strip_coeff_sum w hw]
      refine sum_congr rfl fun m _ => ?_
      rw [strip_coeff_sum w hw,bits_sf,mul_sum]
      exact sum_congr rfl fun n _ => by rw [bits_sf,mul_assoc]

theorem strip_harmonic_uniform (T : Finset (Ideal (𝓞 F))) (hT : ∀ p ∈ T, p ≠ ⊥ ∧ p.IsPrime)
    {κ C δ M : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (hc : 0 ≤ C)
    (count : ∀ Y : ℝ, 1 ≤ Y → |((awayIdeals (F:=F) ∅ Y).card : ℝ) - κ * Y| ≤ C * Y ^ (1 - δ))
    (hm : ∀ Y, 2 ≤ Y → |idealPrimePrefix (F:=F) ∅ Y - log Y| ≤ M)
    (hx : 1 ≤ X) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let S : Set I := T
    let D := (2:ℝ)^T.card * (C + |κ|)
    |idealHarmonic S X - idealHarmonic S (X^(1-r)) - r * idealHarmonic S X| ≤
      2 * (exp (14 * (max M (log 2) + T.card + 1)) * (|excludedResidue T κ| + D + D / δ)) := by
  intro S D
  have h1 := harmonic_estimate T hT hd hd' hc count hm X hx
  have h2 := harmonic_estimate T hT hd hd' hc count hm _ (one_le_rpow hx (sub_nonneg.mpr hr'))
  rw [log_rpow (zero_lt_one.trans_le hx)] at h2
  let k := excludedResidue T κ
  rw [show idealHarmonic S X - idealHarmonic S (X^(1-r)) - r * idealHarmonic S X =
      (1-r)*(idealHarmonic S X-k*log X) -
        (idealHarmonic S (X^(1-r))-k*((1-r)*log X)) by ring,two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ h2)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hr')]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 hr)).trans h1

theorem strip_ideal_bounds (S : Set I) (hx : 1 < X) (hr : 0 ≤ r) (hr' : r ≤ 1)
    {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ t → t ≤ 1-r → g t = 1)
    (hb : ∀ t, 0 ≤ t → 0 ≤ g t ∧ g t ≤ 1) (hz : ∀ t, 1 ≤ t → g t = 0) :
    let x := stripIdealX S X g
    let H := idealHarmonic S X - idealHarmonic S (X^(1-r))
    |∑ a ∈ eligible S X, ∑ b ∈ eligible S X, x a * x b * ordinaryIdealKernel S X a b| ≤ H ∧
    |∑ a ∈ eligible S X, ∑ b ∈ eligible S X, x a * x b * signedIdealEntry S X 0 a b| ≤
      3 * log X * H := by
  intro x H
  let p := normP (S:=S) (X:=X)
  let w := stripProfile S X g
  have hp (q : Places S X) : 1 < p q := one_lt_two.trans_le (normP_lower q)
  have hw (d) (h : X < index p d) : w d = 0 := by
    unfold w stripProfile
    rw [cut,if_neg (not_le.mpr h),smooth_supported hx hz d h,sub_zero]
  have hy := one_le_rpow hx.le (sub_nonneg.mpr hr')
  have hu : X^(1-r) ≤ X := by
    simpa using rpow_le_rpow_of_exponent_le hx.le (show 1-r ≤ 1 by linarith)
  have hn : H = Squarefree.H p (cut p X) - Squarefree.H p (cut p (X^(1-r))) := by
    unfold H
    rw [harmonic_in_cube S (le_refl X),harmonic_in_cube S hu]
  have hd := strip_profile_bound (S:=S) hx hr hg hb hz
  rw [hn]
  unfold x stripIdealX
  constructor
  · rw [strip_kernel_sum w hw _ (tensor (fun q => A (p q)))
      (fun _ ha _ hb => ordinaryIdealKernel_eq ha hb)]
    have eq := ordinary p hp w w
    unfold form at eq
    rw [eq]
    exact energy_le p normP_lower hy hu hd
  rw [strip_kernel_sum w hw (signedIdealEntry S X 0) (Squarefree.kernel p 0)
    (fun _ ha _ hb => logIdealKernel_eq ha hb 0),profile_quadratic p hp w 0,
    zero_mul,zero_sub,abs_neg]
  exact logEnergy_le p normP_lower hy hu hd

theorem strip_ideal_cap (hx : 1 < X) (hr : 0 ≤ r)
    {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ t → t ≤ 1-r → g t = 1)
    (hb : ∀ t, 0 ≤ t → 0 ≤ g t ∧ g t ≤ 1) (hz : ∀ t, 1 ≤ t → g t = 0) (a : I) :
    |stripIdealX S X g a| ≤ cap (normP (S:=S) (X:=X)) := by
  have hp (q : Places S X) : 1 < normP q := one_lt_two.trans_le (normP_lower q)
  rw [stripIdealX,← coeff_mobius hp]
  exact coeff_bound hp (boundary_unit normP (strip_profile_bound hx hr hg hb hz)) _

end QuadraticTwists.Hilbert.Hecke
