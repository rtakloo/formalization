import QuadraticTwists.VarySquareMask
import QuadraticTwists.VarySquareDiagonal

/-! # Linear and square Gaussian tests with two moving conductors, §20.3 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VarySquare
open Sieve Real Filter Topology Finset TraceError PrimeMoment ShortGaussian Gaussian LogTilt

variable (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ}
  {T : ℕ → Finset ℕ} {x y : ℕ → ℕ → ℝ}

def LinearTests (T : ℕ → Finset ℕ) (x y : ℕ → ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ i j s : ℕ, LocalIndex P s → Tendsto (fun k =>
    mean (J k).F (fun t => eigen (J k).F t s *
      ((box (J k) P a).value t * monomial J T x y i j k t))) atTop
        (𝓝 (if s = 1 then wick i*wick j else 0))

def SquareTests (T : ℕ → Finset ℕ) (x y : ℕ → ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ i j s : ℕ, LocalIndex P s → Tendsto (fun k =>
    mean (J k).F (fun t => eigen (J k).F t s *
      ((box (J k) P a).value t ^ 2 * monomial J T x y i j k t))) atTop
        (𝓝 (if s = 1 then (1+1/a)*(wick i*wick j) else 0))

theorem tests (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hsig : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    (hT : ∀ᶠ k in atTop, T k ⊆ shortSet J P a k)
    (hb : RowBound x y) (hr : ReturnLimit T x y) :
    LinearTests J P T x y a ∧ SquareTests J P T x y a := by
  obtain ⟨δ,hd,hh,hc⟩ := subpower_range J ha' hq
  have hu := mask_bound T hb
  have hv := mask_return hT hr
  constructor
  · intro i j s hs
    apply (linear_basis J P E hp hd zero_lt_one hw hc ha hh hsig H.first H.hecke hu hv i j s hs).congr'
    filter_upwards [hT] with k hk
    simp only [mask_monomial J hk]
  intro i j s hs
  have hh' := square_deviation J P E hp hd zero_lt_one hw hc ha hh hsig H F hu hv i j s hs
  obtain ⟨hsize,hlog⟩ := normalizers J P E hp hd zero_lt_one ha hw hc
  have hmain : Tendsto (fun k => expectationTwo (box (J k) P a)) atTop (𝓝 (1+1/a)) := by
    have ht := (hsize.mul (hq.const_add 1)).add hlog
    rw [add_zero,mul_one,add_comm] at ht
    apply ht.congr
    intro k
    have hk := zero_lt_one.trans (weight_gt (J k))
    have hq' := zero_lt_one.trans_le (conductor_ge (J k).D)
    simp only [expectationTwo,Sieve.Box.C,box,Real.log_mul hk.ne' hq'.ne',add_div,
      div_self (Real.log_pos (weight_gt _)).ne']
  have he : Tendsto (fun k => wick i * wick j *
      (if s = 1 then expectationTwo (box (J k) P a) else 0)) atTop
        (𝓝 (if s = 1 then (1+1/a)*(wick i*wick j) else 0)) := by
    by_cases hs' : s = 1
    · simp only [hs',if_true,mul_comm (wick i * wick j)]
      exact hmain.mul_const _
    · simp only [if_neg hs',mul_zero]
      exact tendsto_const_nhds
  have hf := hh'.add he
  rw [zero_add] at hf
  apply hf.congr'
  filter_upwards [hT] with k hk
  simp only [sub_add_cancel,mask_monomial J hk]

end QuadraticTwists.Arithmetic.Joint.VarySquare
