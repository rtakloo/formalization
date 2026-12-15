import QuadraticTwists.TypicalBase
import QuadraticTwists.CenterTest
import QuadraticTwists.RankTail

/-! §21.2. The sign-independent Gaussian estimate at length (Kq)^a.
The comparison with the quadrature model needs only the lower and upper
powers enclosing this length. It is applied with a fixed smooth profile. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LogTilt.RankProfile
open Sieve TraceError Real Filter Topology Finset Typical
open scoped ContDiff Classical

def boxAt (I : Instance) (P : Finset ℕ) (a : ℝ) : Box := ⟨I,P,(K I * I.D.q)^a⟩
def T (I : Instance) := log (K I * I.D.q)
def extension (a : ℝ) (g : ℝ → ℝ) (t : ℝ) := smoothTransition (1+t) * g (a*t)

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

