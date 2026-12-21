import QuadraticTwists.RankLogCoordinates
import QuadraticTwists.RankWeightJet
import QuadraticTwists.Amplitude

/-! # Directional derivatives of the differentiated amplitude, §21.1

The saddle analysis of §§6-7 asks of the logarithmic amplitude only that
all its directional derivatives be bounded by one sequence of constants.
For the differentiated weight the jets are no longer bounded on the whole
axis: they grow like a small power of the variable.  The cutoff of the
dyadic box makes that harmless, since every Leibniz term carries one of
its derivatives, and on the box the logarithm of the variable is bounded
by the range of the box, which the window of §21 keeps inside an absolute
multiple of the tilt.
-/
noncomputable section
namespace QuadraticTwists.Frequency.Rank
open Real Set Arithmetic
open Arithmetic.Sieve (K)
open Arithmetic.MellinBounds (ell)
open Arithmetic.Joint.LogTilt.RankProfile (T)
open Arithmetic.SmoothMellin (E)
open DoublePoisson.Dyadic (scale scale_pos bump)
open Amplitude (cutoff combine mul pull leibniz get tail)
open scoped ContDiff

namespace Jets

/-- The cutoff of the dyadic box and all its derivatives vanish off the
logarithmic box. -/
theorem cutoff_support {x : ℝ} (hx : cutoff x ≠ 0) : x ∈ Icc (log (1/2)) (log 2) := by
  have hh := DoublePoisson.Dyadic.bump_support
    (left_ne_zero_of_mul (show bump (exp x) * exp (x/2) ≠ 0 from hx))
  have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hh.1.le
  have h₂ := Real.log_le_log (Real.exp_pos _) hh.2.le
  rw [Real.log_exp] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem jet_tsupport : ∀ n : ℕ, tsupport (deriv^[n] cutoff) ⊆ Icc (log (1/2)) (log 2) := by
  intro n
  induction n with
  | zero => exact closure_minimal (fun x hx => cutoff_support hx) isClosed_Icc
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact closure_minimal (support_deriv_subset.trans ih) isClosed_Icc

theorem cutoff_vanish (n : ℕ) {x : ℝ} (hx : log 2 < |x|) : deriv^[n] cutoff x = 0 := by
  by_contra h
  have hm := jet_tsupport n (subset_tsupport _ h)
  rw [mem_Icc,show log (1/2) = -log 2 by rw [one_div,Real.log_inv]] at hm
  exact absurd (abs_le.mpr ⟨hm.1,hm.2⟩) (not_le.mpr hx)

/-- A Leibniz product with one factor zero in all orders vanishes. -/
theorem leibniz_zero : ∀ (n : ℕ) {a b : ℕ → ℝ}, (∀ j, a j = 0) → leibniz n a b = 0 := by
  intro n
  induction n with
  | zero => intro a b ha; rw [leibniz,ha 0,zero_mul]
  | succ n ih =>
    intro a b ha
    rw [leibniz,ih (a := tail a) (fun j => ha (j+1)),ih (b := tail b) ha,add_zero]

theorem leibniz_nonneg : ∀ (n : ℕ) {A B : ℕ → ℝ}, (∀ j, 0 ≤ A j) → (∀ j, 0 ≤ B j) →
    0 ≤ leibniz n A B := by
  intro n
  induction n with
  | zero => intro A B hA hB; exact mul_nonneg (hA 0) (hB 0)
  | succ n ih =>
    intro A B hA hB
    exact add_nonneg (ih (fun j => hA (j+1)) hB) (ih hA (fun j => hB (j+1)))

/-- **The support of one factor bounds the Leibniz product.** -/
theorem multiplied_support {a b : ℕ → ℝ × ℝ → ℝ} {A B : ℕ → ℝ} {S : Set (ℝ × ℝ)}
    (hz : ∀ n p, p ∉ S → a n p = 0)
    (ha : ∀ n p, p ∈ S → |a n p| ≤ A n) (hb : ∀ n p, p ∈ S → |b n p| ≤ B n)
    (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n) :
    ∀ n p, |mul a b n p| ≤ combine A B n := by
  intro n p
  by_cases hp : p ∈ S
  · exact Amplitude.leibniz_bound n (fun j => ha j p hp) (fun j => hb j p hp)
  · rw [mul,leibniz_zero n (a := get a p) (fun j => hz j p hp),abs_zero]
    exact leibniz_nonneg n hA hB

end Jets

namespace Amp

/-- The jets of the differentiated weight along a logarithmic ray. -/
def W (J : Instance) (j : ℕ) (a : ℝ) (n : ℕ) (x : ℝ) :=
  E^[n] (RankKernel.V J j) (a * Real.exp x)

theorem V_fun (J : Instance) (j : ℕ) :
    RankKernel.V J j = DiffTrace.weighted J (T J) j 2 := by
  funext y
  rw [RankKernel.V]

theorem W_diff (J : Instance) (hT : 1 ≤ T J) (j : ℕ) {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    HasDerivAt (W J j a n) (W J j a (n+1) x) x := by
  have hs : ContDiffOn ℝ ∞ (RankKernel.V J j) (Ioi 0) := by
    rw [V_fun]
    exact DiffTrace.RankWeight.weight_smooth J hT j
  have hy : (0:ℝ) < a * Real.exp x := by positivity
  have hg : DifferentiableAt ℝ (E^[n] (RankKernel.V J j)) (a * Real.exp x) :=
    ((DiffTrace.RankWeight.E_iter_smooth hs n).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds hy)
  have he := hg.hasDerivAt.comp x ((Real.hasDerivAt_exp x).const_mul a)
  unfold W
  rw [Function.iterate_succ_apply']
  convert he using 1
  unfold Arithmetic.SmoothMellin.E
  ring

theorem W_bound (J : Instance) (j : ℕ) {C : ℕ → ℝ}
    (hC : ∀ (d : ℕ) (y : ℝ), 0 < y → |E^[d] (RankKernel.V J j) y| ≤ C d * Real.exp (|Real.log y| / T J))
    (hT : 1 ≤ T J) {a : ℝ} (ha : 0 < a) {A : ℝ} (hlog : |Real.log a| ≤ A * T J)
    (n : ℕ) {x : ℝ} (hx : |x| ≤ Real.log 2) :
    |W J j a n x| ≤ C n * Real.exp (A + Real.log 2) := by
  have hT0 : (0:ℝ) < T J := by linarith
  have hy : (0:ℝ) < a * Real.exp x := by positivity
  have hC0 : 0 ≤ C n := by
    have := hC n (a * Real.exp x) hy
    have hpos : 0 < Real.exp (|Real.log (a * Real.exp x)| / T J) := Real.exp_pos _
    nlinarith [abs_nonneg (E^[n] (RankKernel.V J j) (a * Real.exp x))]
  have hlg : |Real.log (a * Real.exp x)| ≤ A * T J + Real.log 2 := by
    rw [Real.log_mul ha.ne' (Real.exp_ne_zero _),Real.log_exp]
    exact (abs_add _ _).trans (add_le_add hlog hx)
  have hl2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : |Real.log (a * Real.exp x)| / T J ≤ A + Real.log 2 := by
    rw [div_le_iff₀ hT0]
    nlinarith [abs_nonneg (Real.log (a * Real.exp x))]
  refine (hC n (a * Real.exp x) hy).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) hC0

/-- One coordinate of the differentiated amplitude. -/
def profile (J : Instance) (j : ℕ) (a : ℝ) (X : ℝ × ℝ → ℝ) (d : ℝ × ℝ) :=
  mul (pull (fun n => deriv^[n] cutoff) X d) (pull (W J j a) X d)

theorem profile_diff (J : Instance) (hT : 1 ≤ T J) (j : ℕ) {a : ℝ} (ha : 0 < a)
    {X : ℝ × ℝ → ℝ} {d : ℝ × ℝ} (h : ∀ p s, X (slice p d s) = X p + s * X d) :
    Jet d (profile J j a X d) :=
  Amplitude.derivative (Amplitude.chain d h Amplitude.cutoff_diff)
    (Amplitude.chain d h (W_diff J hT j ha))

theorem profile_zero (J : Instance) (j : ℕ) (a : ℝ) (X : ℝ × ℝ → ℝ) (d p : ℝ × ℝ) :
    profile J j a X d 0 p =
      bump (exp (X p)) * exp (X p / 2) * RankKernel.V J j (a * exp (X p)) := by
  simp [profile,mul,Amplitude.get,leibniz,pull,cutoff,W]

theorem profile_coeff (J : Instance) (hT : 1 ≤ T J) (j : ℕ) {a : ℝ} (ha : 0 < a)
    {A : ℝ} (hlog : |Real.log a| ≤ A * T J) {C : ℕ → ℝ}
    (hC : ∀ (d : ℕ) (y : ℝ), 0 < y → |E^[d] (RankKernel.V J j) y| ≤ C d * Real.exp (|Real.log y| / T J))
    (hC0 : ∀ n, 0 ≤ C n) {Cut : ℕ → ℝ} (hcut : ∀ n x, |deriv^[n] cutoff x| ≤ Cut n)
    (hcut0 : ∀ n, 0 ≤ Cut n)
    {X : ℝ × ℝ → ℝ} {d : ℝ × ℝ} (hx : |X d| ≤ 1) :
    ∀ n p, |profile J j a X d n p| ≤ combine Cut (fun n => C n * Real.exp (A + Real.log 2)) n := by
  have hA2 : (0:ℝ) ≤ Real.exp (A + Real.log 2) := (Real.exp_pos _).le
  refine Jets.multiplied_support (S := {p | |X p| ≤ Real.log 2}) ?_ ?_ ?_ hcut0 ?_
  · intro n p hp
    rw [pull,Jets.cutoff_vanish n (not_le.mp hp),mul_zero]
  · intro n p _
    exact Amplitude.pull_bound hx hcut n p
  · intro n p hp
    rw [pull,abs_mul,abs_pow]
    refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)).trans ?_
    exact W_bound J j hC hT ha hlog n hp
  · intro n
    exact mul_nonneg (hC0 n) hA2

/-- The differentiated amplitude of a box. -/
def product (J : Instance) (j l u : ℕ) (b : ℤ × ℤ) (d : ℝ × ℝ) :=
  mul (profile J j ((u:ℝ)*scale b.1) Prod.fst d) (profile J l (scale b.2) Prod.snd d)

theorem product_zero (J : Instance) (j l : ℕ) {u : ℕ} (hu : 0 < u) (b : ℤ × ℤ) (d p : ℝ × ℝ) :
    (product J j l u b d 0 p : ℂ) = window J j l u b p := by
  have hm := scale_pos b.1
  have hn := scale_pos b.2
  have he (m : ℤ) (t : ℝ) : DoublePoisson.Dyadic.cut m (scale m * exp t) = bump (exp t) := by
    unfold DoublePoisson.Dyadic.cut
    rw [mul_div_cancel_left₀ _ (scale_pos m).ne']
  have hc : exp (center p) = exp (p.1/2) * exp (p.2/2) := by
    rw [center,add_div,Real.exp_add]
  simp only [product,mul,leibniz,Amplitude.get,profile_zero,window,DoublePoisson.Dyadic.box,he,hc]
  rw [← mul_assoc (u:ℝ)]
  push_cast
  ring

theorem product_diff (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) {u : ℕ} (hu : 0 < u)
    (b : ℤ × ℤ) (d : ℝ × ℝ) : Jet d (product J j l u b d) :=
  Amplitude.derivative
    (profile_diff J hT j (mul_pos (Nat.cast_pos.mpr hu) (scale_pos b.1))
      (X := Prod.fst) (fun _ _ => rfl))
    (profile_diff J hT l (scale_pos b.2) (X := Prod.snd) (fun _ _ => rfl))

end Amp

/-- **One sequence of directional derivative constants serves every box of
bounded logarithmic range**, every twist and every differentiated weight.
-/
theorem amplitudes (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (j l : ℕ) (A : ℝ) :
    ∃ (D₀ : ℕ → ℝ) (K₀ : ℝ), ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ u : ℕ, 0 < u → ∀ b : ℤ × ℤ, |Real.log ((u:ℝ) * scale b.1)| ≤ A * T J →
        |Real.log (scale b.2)| ≤ A * T J → amplitude (window J j l u b) D₀ := by
  obtain ⟨Cut,hcut⟩ := Amplitude.cutoff_bounds
  obtain ⟨Cj,Kj,hCj,hj⟩ := DiffTrace.RankWeight.V_jets st hgs j
  obtain ⟨Cl,Kl,hCl,hl⟩ := DiffTrace.RankWeight.V_jets st hgs l
  have hcut0 : ∀ n, 0 ≤ Cut n := fun n => (abs_nonneg _).trans (hcut n 0)
  refine ⟨combine (combine Cut (fun n => Cj n * Real.exp (A + Real.log 2)))
      (combine Cut (fun n => Cl n * Real.exp (A + Real.log 2))),max Kj Kl,?_⟩
  intro J hk hT hTe hell u hu b hb1 hb2
  obtain ⟨ha,hb⟩ := max_le_iff.mp hk
  refine ⟨window_band J j l u b,?_⟩
  intro d hd
  have hx : |d.1| ≤ 1 := by rcases hd with rfl|rfl|rfl <;> norm_num
  have hy : |d.2| ≤ 1 := by rcases hd with rfl|rfl|rfl <;> norm_num
  refine ⟨fun n p => (Amp.product J j l u b d n p : ℂ),
    funext (Amp.product_zero J j l hu b d),?_,?_⟩
  · intro n p
    exact (Amp.product_diff J hT j l hu b d n p).ofReal_comp
  · intro n p
    rw [Complex.norm_real,Real.norm_eq_abs]
    refine Amplitude.multiplied ?_ ?_ n p
    · exact Amp.profile_coeff J hT j (mul_pos (Nat.cast_pos.mpr hu) (scale_pos b.1)) hb1
        (hj J ha hT hTe hell) hCj hcut hcut0 (X := Prod.fst) (d := d) hx
    · exact Amp.profile_coeff J hT l (scale_pos b.2) hb2
        (hl J hb hT hTe hell) hCl hcut hcut0 (X := Prod.snd) (d := d) hy
end QuadraticTwists.Frequency.Rank
