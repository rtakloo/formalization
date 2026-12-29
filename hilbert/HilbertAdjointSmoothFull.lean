import HilbertAdjointContourError
import HilbertAdjointZetaStrip
import HilbertAdjointRightEdge
import HilbertAdjointMellinSeries
import HilbertAdjointFiniteSeries

/-! §29, lines 6945–6959. Uniform approximation before truncation.
The numerator is evaluated at 1+s and the deleted zeta at 2(1+s).
No Satake condition is needed at the deleted places. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Complex Set MeasureTheory Filter
open scoped Classical Real Topology
set_option maxHeartbeats 2000000
variable {F : Type} [Field F] [NumberField F]
variable (E : Finset (FinitePlace F))
local notation "P" => FinitePlace F

def adjointSmoothRatio (L : ℂ → ℂ) (s : ℂ) : ℂ := L (1+s) / adjointZetaDen E s

theorem adjoint_smooth_initial (a : P → ℂˣ) (L : ℂ → ℂ)
    (ha : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1)
    (hp : ∀ s : ℂ, 1 < s.re →
      HasProd (fun w : {w : P // w ∉ E} => adjointEulerFactor w.val (a w.val) s) (L s))
    (Y : ℝ) (hy : 0 < Y) :
    let z := fun t : ℝ => (1:ℂ)+t*I
    let f := fun t => adjointSmoothRatio E L (z t) * (Y:ℂ)^(z t) * Gamma (z t)
    Integrable f ∧ HasSum (adjointSmoothedTerm (S:=mixedPrimeSet E) E a Y)
      ((1/(2*π):ℝ) • ∫ t, f t) := by
  intro z f
  let b := fun w => if w ∈ E then (1:ℂˣ) else a w
  have hb (w) : ‖(b w:ℂ)‖ = 1 := by
    by_cases hw : w ∈ E
    · simp [b,hw]
    simp [b,hw,ha w hw]
  have hval (t : ℝ) : adjointInitialRatio E b (z t) = adjointSmoothRatio E L (z t) := by
    have e := (hp (1+z t) (by simp [z])).tprod_eq
    unfold adjointInitialRatio adjointSmoothRatio adjointZetaDen
    rw [← e]
    refine congrArg (· / _) (tprod_congr fun w => ?_)
    simp only [b,if_neg w.property]
  have coeff (J : Ideal (𝓞 F)) : wwEulerCoeff E (fun w => (b w:ℂ)) J =
      wwEulerCoeff E (fun w => (a w:ℂ)) J := by
    unfold wwEulerCoeff
    split
    · rfl
    refine finprod_congr fun w => ?_
    by_cases hw : w ∈ E <;> simp [wwEulerFactor,b,hw]
  have hterm : adjointSmoothedTerm (S:=mixedPrimeSet E) E b Y = adjointSmoothedTerm E a Y := by
    funext j
    rw [adjointSmoothedTerm,adjointSmoothedTerm,coeff]
  have h := adjoint_initial_contour E b (fun w => (mixed_prime_mem E w).symm)
    (adjoint_base_primes E) hb Y hy
  dsimp only at h
  simp_rw [hterm,show ∀ t : ℝ, adjointInitialRatio E b (1+t*I) =
    adjointSmoothRatio E L (1+t*I) from hval] at h
  exact h

theorem adjoint_smooth_full (η B : ℝ) (hη : 0 < η) (hs : η < 1/8)
    (hb : 0 < B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℝ in atTop, ∀ (a : P → ℂˣ) (L : ℂ → ℂ),
    let S := {z : ℂ | 1-η ≤ z.re ∧ |z.im| ≤ 2*(Real.log K)^2}
    (∀ w ∉ E, ‖(a w:ℂ)‖ = 1) →
    (∀ s : ℂ, 1 < s.re →
      HasProd (fun w : {w : P // w ∉ E} => adjointEulerFactor w.val (a w.val) s) (L s)) →
    DifferentiableOn ℂ L S → (∀ z ∈ S, L z ≠ 0) → (∀ z ∈ S, ‖L z‖ ≤ K^B) →
    let f := adjointSmoothedTerm (S:=mixedPrimeSet E) E a (K^(1/16:ℝ))
    Summable f ∧ ‖(∑' b, f b) - L 1 / adjointZetaDen E 0‖ < ε := by
  let d := η/256
  let r := -η/4
  let C := Real.exp (∑' w : P, adjointZetaMajorant w)
  have hd : 0 < d := by unfold d; positivity
  have hr : -1/8 ≤ r := by unfold r; linarith
  have hn : r < 0 := by unfold r; linarith
  have hδ : d+d < -r/16 := by unfold d r; linarith
  filter_upwards [adjoint_tempered_strip E η B d hη hs hb hd,
    adjoint_contour_uniform hr hn (d+d) 1 hδ he,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop C),
    eventually_ge_atTop (Real.exp (adjointLogCap E 2) * C),
    eventually_ge_atTop (1:ℝ)] with K strip shift cap tailCap hk
  intro a L S ha hp diff nz poly f
  let T := (Real.log K)^2
  let Y := K^(1/16:ℝ)
  have hk' : 0 < K := by linarith
  have hy : 0 < Y := by unfold Y; positivity
  have hsub : Icc (1+r) 2 ×ℂ Icc (-T) T ⊆ S := by
    intro z hz
    have ht := abs_le.mpr hz.2
    exact ⟨by unfold r at *; linarith [hz.1.1],ht.trans (by unfold T; nlinarith [sq_nonneg (Real.log K)])⟩
  obtain ⟨hhol,hbound⟩ := adjoint_ratio_rectangle E hr L (diff.mono hsub)
  have bound (s : ℂ) (h : s ∈ Icc r 1 ×ℂ Icc (-T) T) :
      ‖adjointSmoothRatio E L s‖ ≤ K^(d+d) := by
    have hh := strip a L ha hp diff nz poly (1+s)
      (by rw [add_re,one_re]; have := h.1.1; unfold r at this; linarith)
      (by rw [add_im,one_im,zero_add]; exact abs_le.mpr h.2)
    rw [Real.rpow_add hk']
    exact (hbound s h).trans (mul_le_mul hh cap (Real.exp_pos _).le (by positivity))
  have tail (t : ℝ) (_ : T ≤ |t|) : ‖adjointSmoothRatio E L (1+t*I)‖ ≤ K^(1:ℝ) := by
    let s := (1:ℂ)+t*I
    have hs' : (1+s).re = 2 := by simp [s]; norm_num
    have hL := adjoint_right_edge E a ha (1+s) hs' (L (1+s)) (hp _ (by rw [hs']; norm_num))
    have hz := ((adjoint_zeta_strip E).2 s (by simp [s]; norm_num)).2
    rw [adjointSmoothRatio,div_eq_mul_inv,norm_mul,Real.rpow_one]
    exact (mul_le_mul hL hz (norm_nonneg _) (Real.exp_pos _).le).trans tailCap
  obtain ⟨hi,hval⟩ := adjoint_smooth_initial E a L ha hp Y hy
  have hfin := shift (adjointSmoothRatio E L) hhol bound tail hi
  refine ⟨hval.summable,?_⟩
  rw [show (∑' b, f b) = _ from hval.tsum_eq]
  simpa only [adjointSmoothRatio,add_zero] using hfin

theorem adjoint_smooth_rectangle (η B : ℝ) (hη : 0 < η) (hs : η < 1/8)
    (hb : 0 < B) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℝ in atTop, ∀ (a : P → ℂˣ) (L : ℂ → ℂ),
    let S := {z : ℂ | 1-η ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 2*(Real.log K)^2}
    (∀ w ∉ E, ‖(a w:ℂ)‖ = 1) →
    (∀ s : ℂ, 1 < s.re →
      HasProd (fun w : {w : P // w ∉ E} => adjointEulerFactor w.val (a w.val) s) (L s)) →
    DifferentiableOn ℂ L S → (∀ z ∈ S, L z ≠ 0) → (∀ z ∈ S, ‖L z‖ ≤ K^B) →
    let f := adjointSmoothedTerm (S:=mixedPrimeSet E) E a (K^(1/16:ℝ))
    Summable f ∧ ‖(∑' b, f b) - L 1 / adjointZetaDen E 0‖ < ε := by
  filter_upwards [adjoint_smooth_full E η B hη hs hb he,
    (tendsto_rpow_atTop hb).eventually (eventually_ge_atTop (Real.exp (adjointLogCap E 2)))]
    with K full hk
  intro a L S ha hp diff nz poly f
  have eq (z : ℂ) (hz : 1 < z.re) : L z = Complex.exp (adjointEulerLog E a z) :=
    (hp z hz).unique (adjoint_euler_log_bound E a ha z.re hz z le_rfl).1
  have analytic : DifferentiableOn ℂ L {z : ℂ | 1 < z.re} :=
    (adjoint_log_holomorphic E a ha).cexp.congr eq
  refine full a L ha hp ?_ ?_ ?_
  · intro z hz
    by_cases h : 1 < z.re
    · exact (analytic.differentiableAt
        ((isOpen_lt continuous_const continuous_re).mem_nhds h)).differentiableWithinAt
    have hlt : z.re < 2 := by linarith
    refine (diff z ⟨hz.1,hlt.le,hz.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_re continuous_const).mem_nhds hlt)] with w hw h'
    exact ⟨hw.1,le_of_lt h',hw.2⟩
  · intro z hz
    by_cases h : z.re ≤ 2
    · exact nz z ⟨hz.1,h,hz.2⟩
    rw [eq z (by linarith)]
    exact Complex.exp_ne_zero _
  intro z hz
  by_cases h : z.re ≤ 2
  · exact poly z ⟨hz.1,h,hz.2⟩
  rw [eq z (by linarith),Complex.norm_exp]
  exact (Real.exp_le_exp.mpr ((re_le_norm _).trans
    (adjoint_euler_log_bound E a ha 2 one_lt_two z (le_of_not_ge h)).2)).trans hk

end QuadraticTwists.Hilbert.Hecke
