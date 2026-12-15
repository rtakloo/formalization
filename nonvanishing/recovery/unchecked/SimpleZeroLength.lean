import QuadraticTwists.LogTiltLength
import QuadraticTwists.TypicalLimit
import QuadraticTwists.RankTail

/-! §21.2. The sign-independent Gaussian estimate at length (Kq)^a.
The comparison with the quadrature model needs only the lower and upper
powers enclosing this length. It is applied with a fixed smooth profile. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError ShortGaussian Real Filter Topology Finset Typical
open scoped ContDiff Classical

def boxAt (I : Instance) (P : Finset ℕ) (a : ℝ) : Box := ⟨I,P,(K I * I.D.q)^a⟩
def T (I : Instance) := log (K I * I.D.q)
def extension (a : ℝ) (g : ℝ → ℝ) (t : ℝ) := smoothTransition (1+t) * g (a*t)
def M (I : Instance) (P : Finset ℕ) (a : ℝ) (w : ℝ → ℝ) (i : Fin I.F.d) :=
  rawTaperOf (boxAt I P a) w i / (2*factor I P*T I)

theorem extension_eq (a : ℝ) (g : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    extension a g x = g (a*x) := by
  rw [extension,smoothTransition.one_of_one_le (by linarith : 1 ≤ 1+x),one_mul]

theorem extension_test {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Rank.Test a g) :
    ContDiff ℝ ∞ (extension a g) ∧ HasCompactSupport (extension a g) ∧
    ∀ x, 1 ≤ x → extension a g x = 0 := by
  obtain ⟨hd,c,hc,hs⟩ := hg
  have he : ∀ x, 1 ≤ x → extension a g x = 0 := by
    intro x hx
    rw [extension_eq a g (zero_le_one.trans hx)]
    exact hs _ (hc.le.trans (le_mul_of_one_le_right ha.le hx))
  refine ⟨(smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (hd.comp (contDiff_const.mul contDiff_id)),?_,he⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1))
  intro t ht
  refine ⟨le_of_not_gt fun h => ht ?_, le_of_not_gt fun h => ht (he t h.le)⟩
  rw [extension,smoothTransition.zero_of_nonpos (by linarith : 1+t ≤ 0),zero_mul]

theorem small_eq (I : Instance) (P : Finset ℕ) {x y z : ℝ} (hx : z ≤ x) (hy : z ≤ y) :
    small ⟨I,P,x⟩ z = small ⟨I,P,y⟩ z := by
  ext p
  simp only [small,Box.support,primes,mem_filter,mem_sdiff,mem_range,Nat.lt_succ_iff]
  by_cases h : (p:ℝ) ≤ z
  · simp [h,Nat.le_floor (h.trans hx),Nat.le_floor (h.trans hy)]
  · simp [h]

variable (J : ℕ → Instance) (P : Finset ℕ) {δ m a : ℝ}
    (hd : 0 ≤ δ) (hm : 0 < m) (ha : 0 < a) (ha' : a < Residue.length δ)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ m*K (J k)^δ)

include hd ha' in
theorem short : a*(1+δ) < (1-2*δ)/3 := by
  unfold Residue.length at ha'
  rw [lt_div_iff₀ (by positivity)] at ha'
  linarith

include ha hm hw hq in
theorem upper_power {b : ℝ} (hb : a*(1+δ) < b) :
    ∀ᶠ k in atTop, (boxAt (J k) P a).X ≤ K (J k)^b := by
  obtain ⟨U,hU,hu⟩ := conductor J hm hw hq
  have hu' := hU.const_mul a
  filter_upwards [hu,hu'.eventually_lt_const hb] with k hk h₁
  have hk' := weight_gt (J k)
  have hq' := zero_lt_one.trans_le (conductor_ge (J k).D)
  have hK := zero_lt_one.trans hk'
  change (K (J k) * ((J k).D.q:ℝ))^a ≤ _
  rw [← log_le_log_iff (by positivity) (by positivity), log_rpow (by positivity),log_rpow hK]
  rw [← div_le_iff₀ (log_pos hk'),mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hk ha.le).trans h₁.le

include hd ha ha' hm hw hq in
theorem envelope :
    ∀ᶠ k in atTop, K (J k)^a ≤ (boxAt (J k) P a).X ∧
      (boxAt (J k) P a).X ≤ K (J k) ∧
      (boxAt (J k) P a).X^2*Y (K (J k))^(2*degree (K (J k))) ≤ K (J k) := by
  have hs := short hd ha'
  obtain ⟨b,hb,hb'⟩ := exists_between (show a*(1+δ) < 1/3 by linarith)
  filter_upwards [upper_power J P hm ha hw hq hb,
    hw.eventually (lengths (show 0 < b by nlinarith) hb')] with k hx h₂
  have hk' := weight_gt (J k)
  have hp := zero_lt_one.trans hk'
  have ht := zero_lt_one.trans_le (conductor_ge (J k).D)
  refine ⟨rpow_le_rpow (zero_lt_one.trans hk').le
    (le_mul_of_one_le_right (zero_lt_one.trans hk').le (conductor_ge _)) ha.le,
    hx.trans (rpow_le_self_of_one_le hk'.le (by linarith)),?_⟩
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold boxAt; dsimp; positivity) hx 2)
    (pow_nonneg (by unfold Y; positivity) _)).trans h₂.2.2.2.2.2

theorem argument (I : Instance) (P : Finset ℕ) (g : ℝ → ℝ) {a x : ℝ}
    (h : 0 < a) (hx : 1 ≤ x) :
    extension a g (log x / log (boxAt I P a).X) = g (log x / T I) := by
  have h₁ := zero_lt_one.trans (weight_gt I)
  have h₂ := zero_lt_one.trans_le (conductor_ge I.D)
  have he : 0 < T I := log_pos ((weight_gt I).trans_le
    (le_mul_of_one_le_right h₁.le (conductor_ge I.D)))
  change extension a g (log x / log ((K I * (I.D.q:ℝ))^a)) = _
  rw [log_rpow (by positivity)]
  change extension a g (log x / (a * T I)) = _
  rw [extension_eq _ _ (div_nonneg (log_nonneg hx) (by positivity))]
  congr 1
  field_simp
  ring

end QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
