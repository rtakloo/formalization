import QuadraticTwists.LogCoordinates
import QuadraticTwists.RankApplyPoisson

/-! # Logarithmic coordinates for the differentiated kernel, §21.1

`LogCoordinates` for the two differentiated weights.  The change of
variables, the angular integral and the square-root Jacobian are the
§§6-7 computation, which does not see the weight; what changes is the
amplitude, which now carries the two differentiated weights.
-/
noncomputable section
namespace QuadraticTwists.Frequency.Rank
open Real MeasureTheory Set Arithmetic Poisson DoublePoisson
open Arithmetic.Petersson (bessel order)
open Arithmetic.Angular (character)
open scoped ContDiff
open Arithmetic.Joint.LogTilt.RankProfile
variable {u : ℕ}

/-- The logarithmic-coordinate amplitude of the differentiated kernel. -/
def window (J : Instance) (j l u : ℕ) (b : ℤ × ℤ) (p : ℝ × ℝ) : ℂ :=
  let x := Dyadic.scale b.1 * exp p.1
  let y := Dyadic.scale b.2 * exp p.2
  ((Dyadic.box b (x,y) * exp (center p) * RankKernel.V J j (u*x) *
    RankKernel.V J l y : ℝ) : ℂ)

theorem window_band (J : Instance) (j l u : ℕ) (b : ℤ × ℤ) (p : ℝ × ℝ)
    (hp : window J j l u b p ≠ 0) : band p := by
  let x := Dyadic.scale b.1 * exp p.1
  let y := Dyadic.scale b.2 * exp p.2
  have hs : Dyadic.box b (x,y) ≠ 0 := by
    intro h
    apply hp
    simp [window,x,y] at h ⊢
    simp [h]
  have hl := Dyadic.box_support b (show (x,y) ∈ Function.support (Dyadic.box b) from hs)
  have h (m : ℤ) (z : ℝ) (hh : Dyadic.scale m * exp z ∈ Dyadic.band m) :
      1/2 ≤ exp z ∧ exp z ≤ 2 := by
    refine ⟨le_of_mul_le_mul_left ?_ (Dyadic.scale_pos m),
      le_of_mul_le_mul_left hh.2 (Dyadic.scale_pos m)⟩
    simpa [mul_one_div] using hh.1
  exact ⟨(h _ _ hl.1).1,(h _ _ hl.1).2,(h _ _ hl.2).1,(h _ _ hl.2).2⟩

theorem window_continuous (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) (hu : 0 < u)
    (b : ℤ × ℤ) : Continuous (window J j l u b) := by
  let M := Dyadic.scale b.1
  let N := Dyadic.scale b.2
  have hx : Continuous (fun p : ℝ × ℝ => pos M p.1) := by unfold pos; fun_prop
  have hy : Continuous (fun p : ℝ × ℝ => pos N p.2) := by unfold pos; fun_prop
  have hw := (Dyadic.partition.smooth b).continuous.comp (hx.prodMk hy)
  have hc : Continuous (fun p => exp (center p)) := by unfold center; fun_prop
  have hr (i : ℕ) (f : ℝ × ℝ → ℝ) (hf : Continuous f) (h : ∀ p, 0 < f p) :
      Continuous (fun p => RankKernel.V J i (f p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (DiffTrace.WeightSmooth.weight_two J hT i (h p)).continuousAt.comp hf.continuousAt
  have ha := hr j (fun p => (u:ℝ)*pos M p.1) (continuous_const.mul hx)
    (fun p => mul_pos (Nat.cast_pos.mpr hu) (pos_pos (Dyadic.scale_pos _) _))
  have hd := hr l _ hy (fun p => pos_pos (Dyadic.scale_pos _) _)
  exact Complex.continuous_ofReal.comp (((hw.mul hc).mul ha).mul hd)

theorem window_compact (J : Instance) (j l u : ℕ) (b : ℤ × ℤ) :
    HasCompactSupport (window J j l u b) := by
  let R := Icc (log (1/2)) (log 2)
  have hR : IsCompact R := isCompact_Icc
  apply HasCompactSupport.of_support_subset_isCompact (hR.prod hR)
  intro p hp
  obtain ⟨hx,hx',hy,hy'⟩ := window_band J j l u b p hp
  have hl (x : ℝ) (ha : 1/2 ≤ exp x) (hb : exp x ≤ 2) : x ∈ R :=
    ⟨(log_le_iff_le_exp (by norm_num)).mpr ha,(le_log_iff_exp_le (by norm_num)).mpr hb⟩
  exact ⟨hl _ hx hx',hl _ hy hy'⟩

def source (J : Instance) (j l u v c Q : ℕ) (b z : ℤ × ℤ) (x y : ℝ) :=
  cut Dyadic.partition (RankKernel.F J j l u v c) b (x,y) *
    character c Q z.1 z.2 x y

theorem source_support (J : Instance) (j l u v c Q : ℕ) (b z : ℤ × ℤ)
    (x y : ℝ) (h : source J j l u v c Q b z x y ≠ 0) : 0 < x ∧ 0 < y :=
  DoublePoisson.Rank.support_kernel J j l u v c (x,y)
    (right_ne_zero_of_mul (left_ne_zero_of_mul h))

theorem source_point (J : Instance) (j l u v c Q : ℕ) (b z : ℤ × ℤ) (p : ℝ × ℝ) :
    let M := Dyadic.scale b.1
    let N := Dyadic.scale b.2
    let x := pos M p.1
    let y := pos N p.2
    ((x*y:ℝ):ℂ)*source J j l u v c Q b z x y =
      ((√(M*N)/(2*π):ℝ):ℂ) * (window J j l u b p *
        ∫ t in -π..π, Saddle.wave (phase (angular v M N c)
          (step M c Q * z.1) (step N c Q * z.2) t (order J) p)) := by
  have hm := Dyadic.scale_pos b.1
  have hn := Dyadic.scale_pos b.2
  have hx := pos_pos hm p.1
  have hy := pos_pos hn p.2
  dsimp only
  simp_rw [phase_wave]
  rw [intervalIntegral.integral_const_mul,Arithmetic.Angular.full_angle,
    ← angle_scale hm hn v c p,source,cut,RankKernel.F]
  dsimp only
  rw [if_pos ⟨hx,hy⟩]
  exact factor_jacobian (mul_pos hx hy) (center_sqrt hm hn p) _ _ _ _ _

/-- **The exact formula in logarithmic coordinates**, zero frequency
included. -/
theorem log_all (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) (hu : 0 < u)
    (v c Q : ℕ) (b z : ℤ × ℤ) :
    let M := Dyadic.scale b.1
    let N := Dyadic.scale b.2
    transform (c*Q) (cut Dyadic.partition (RankKernel.F J j l u v c) b) z =
      ((√(M*N)/(2*π):ℝ):ℂ) * integral (window J j l u b) (angular v M N c)
        (step M c Q * z.1) (step N c Q * z.2) (order J) := by
  let M := Dyadic.scale b.1
  let N := Dyadic.scale b.2
  have hm := Dyadic.scale_pos b.1
  have hn := Dyadic.scale_pos b.2
  dsimp only
  change (∫ x : ℝ, ∫ y : ℝ, source J j l u v c Q b z x y) = _
  rw [change_two hm hn _ (source_support J j l u v c Q b z),
    reorder _ (window_continuous J hT j l hu b) (window_compact J j l u b),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  dsimp only
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun s =>
    source_point J j l u v c Q b z (r,s))

def LogForm (J : Instance) (j l u v c Q : ℕ) (b : ℤ × ℤ) :=
  let M := Dyadic.scale b.1
  let N := Dyadic.scale b.2
  ∀ z : ℤ × ℤ, z ≠ 0 →
    transform (c*Q) (cut Dyadic.partition (RankKernel.F J j l u v c) b) z =
      ((√(M*N)/(2*π):ℝ):ℂ) * integral (window J j l u b) (angular v M N c)
        (step M c Q * z.1) (step N c Q * z.2) (order J)

theorem log_form (J : Instance) (hT : 1 ≤ T J) (j l : ℕ) {v c Q : ℕ} (hu : 0 < u)
    (b : ℤ × ℤ) : LogForm J j l u v c Q b :=
  fun z _ => log_all J hT j l hu v c Q b z

end QuadraticTwists.Frequency.Rank
