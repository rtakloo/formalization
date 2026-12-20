import QuadraticTwists.RankFirstAFE
import QuadraticTwists.Kernel
import QuadraticTwists.RankWeightSmooth

/-! # The two differentiated weights in the double Poisson kernel -/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankKernel
open Real MeasureTheory Set Filter Topology Joint.LogTilt.RankProfile
open Petersson (bessel order argument)
open scoped ContDiff

def V (J : Instance) (j : ℕ) (x : ℝ) :=
  DiffTrace.weighted J (T J) j 2 x

def F (J : Instance) (j l u v c : ℕ) (p : ℝ × ℝ) : ℂ :=
  if 0 < p.1 ∧ 0 < p.2 then
    ((V J j (u*p.1)*V J l p.2 / √(p.1*p.2) * bessel (order J) (4*π*√(v*p.1*p.2)/c):ℝ):ℂ)
  else 0

def I₀ (J : Instance) (j l : ℕ) (u v : ℝ) :=
  ∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ),
    V J j (u*x)*V J l y / √(x*y) * bessel (order J) (4*π*√(v*x*y)/J.D.q)

theorem F_nat (J : Instance) (j l u v c m n : ℕ) :
    F J j l u v c (m,n) =
      ((V J j ↑(u*m) * V J l n / (√(m:ℝ) * √(n:ℝ)) * bessel (order J) (argument (v*m) n c) : ℝ):ℂ) := by
  rcases Nat.eq_zero_or_pos m with hm|hm
  · simp [F,hm]
  rcases Nat.eq_zero_or_pos n with hn|hn
  · simp [F,hn]
  unfold F
  dsimp only
  rw [if_pos (And.intro (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)),
    ← Nat.cast_mul u m,Real.sqrt_mul (Nat.cast_nonneg m),
    Petersson.argument,Nat.cast_mul v m]

theorem zero (J : Instance) (j l u v : ℕ) :
    (∫ x : ℝ, ∫ y : ℝ, F J j l u v J.D.q (x,y)) = (I₀ J j l u v:ℂ) := by
  let g := fun x y : ℝ => V J j (u*x)*V J l y / √(x*y) * bessel (order J) (4*π*√(v*x*y)/J.D.q)
  have he (x : ℝ) : (∫ y : ℝ, F J j l u v J.D.q (x,y)) =
      (Ioi (0:ℝ)).indicator (fun x => ((∫ y in Ioi (0:ℝ), g x y:ℝ):ℂ)) x := by
    by_cases h : 0 < x
    · have hf : (fun y : ℝ => F J j l u v J.D.q (x,y)) =
          (Ioi (0:ℝ)).indicator (fun y => (g x y:ℂ)) := by
        funext y
        simp [F,h,g,Set.indicator]
      rw [hf,integral_indicator measurableSet_Ioi,integral_complex_ofReal,indicator_of_mem (show x ∈ Ioi (0:ℝ) from h)]
    · simp [F,h,Set.indicator]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi,integral_complex_ofReal]
  rfl
 
/-- **The differentiated kernel is smooth in the open quadrant.**  The
same statement as for the undifferentiated kernel of §5, with the two
differentiated weights in place of the smooth cutoffs; their smoothness
is the vertical Mellin integral differentiated under the integral sign. -/
theorem smooth (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) {u v : ℕ} (hu : 0 < u)
    (hv : 0 < v) (c : ℕ) {p : ℝ × ℝ} (hx : 0 < p.1) (hy : 0 < p.2) :
    ContDiffAt ℝ ∞ (F J j l u v c) p := by
  have h1 : ContDiffAt ℝ ∞ Prod.fst p := contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ Prod.snd p := contDiffAt_snd
  have h3 := (contDiffAt_const (c := (u:ℝ))).mul h1
  have h4 := (contDiffAt_const (c := (v:ℝ))).mul h1
  have he := ((DiffTrace.WeightSmooth.weight_two J hT j
      (mul_pos (Nat.cast_pos.mpr hu) hx)).comp p h3).mul
    ((DiffTrace.WeightSmooth.weight_two J hT l hy).comp p h2)
  have hq := (h1.mul h2).sqrt (mul_pos hx hy).ne'
  have ht := (h4.mul h2).sqrt (mul_pos (mul_pos (Nat.cast_pos.mpr hv) hx) hy).ne'
  have hb := (Kernel.bessel_smooth (order J)).contDiffAt.comp p
    (((contDiffAt_const (c := 4*π)).mul ht).div_const c)
  have hd := (he.div hq (Real.sqrt_pos.mpr (mul_pos hx hy)).ne').mul hb
  apply (Complex.ofRealCLM.contDiff.contDiffAt.comp p hd).congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds hx),
    continuous_snd.continuousAt.eventually (eventually_gt_nhds hy)] with q hq1 hq2
  rw [F,if_pos ⟨hq1,hq2⟩]
  rfl

/-- **The cut kernel is smooth with compact support in the quadrant.**
This is the form the double Poisson summation consumes. -/
theorem smooth_cut (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) {u v : ℕ} (hu : 0 < u)
    (hv : 0 < v) (c : ℕ) (W : ℝ × ℝ → ℂ) (hw : ContDiff ℝ ∞ W)
    (hc : HasCompactSupport W) (hs : tsupport W ⊆ {p | 0 < p.1 ∧ 0 < p.2}) :
    ContDiff ℝ ∞ (fun p => W p * F J j l u v c p) ∧
      HasCompactSupport (fun p => W p * F J j l u v c p) ∧
      ∀ p, W p * F J j l u v c p ≠ 0 → 0 < p.1 ∧ 0 < p.2 := by
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hc.mul_right (f' := F J j l u v c), ?_⟩
  · intro p
    by_cases h : p ∈ tsupport W
    · exact hw.contDiffAt.mul (smooth J hT j l hu hv c (hs h).1 (hs h).2)
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport W).isOpen_compl.eventually_mem h] with q hq
      have hz : W q = 0 := by_contra fun hn => hq (subset_tsupport W hn)
      simp [hz]
  · intro p h
    exact hs (subset_tsupport W (left_ne_zero_of_mul h))

def G (J : Instance) (j l : ℕ) (u v x : ℝ) :=
  V J j (u*x)*(DiffTrace.B J (T J) l (v*x) - V J l (v*x))/x

end QuadraticTwists.Arithmetic.RankKernel
