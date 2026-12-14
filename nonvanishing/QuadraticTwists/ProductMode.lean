import QuadraticTwists.ProductTruncate
import QuadraticTwists.LogCoordinates
import QuadraticTwists.Amplitude
import QuadraticTwists.Directions

/-! # Two-conductor Fourier integrals in logarithmic coordinates -/
noncomputable section
namespace QuadraticTwists.Arithmetic.ProductTail
open Sieve Real Finset DoublePoisson Poisson ProductPeriod TraceError Frequency
open MixedTrace (firstPeriod secondPeriod)
open scoped Classical

variable (P : Pair) {u v j : ℕ} {b : ℤ × ℤ} {ξ : ℝ}

theorem step_stretch {D : Primitive} {Q : ℕ} (i : Period Q D)
    (M c : ℝ) (a : ℤ) :
    step M c Q * ((i.copies*a:ℤ):ℝ) = step M c D.q * a := by
  have he : (Q:ℝ) = i.copies*(D.q:ℝ) := by exact_mod_cast i.exact_period
  have hi := i.pos
  rw [step,step,he,Int.cast_mul,Int.cast_natCast]
  have hx : (i.copies:ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  rw [mul_left_comm c,div_mul_eq_div_div_swap]
  field_simp
  rw [show 2*π*M*((i.copies:ℝ)*a) = (2*π*M*a)*i.copies by ring,mul_div_mul_right _ _ hx]

theorem log_mode (hu : 0 < u) (z : ℤ × ℤ) (hz : z ≠ 0) :
    modes P u v j b z =
      ProductPeriod.coeff (Gauss.data P.D₁) (Gauss.data P.D₂) (j+1) v z.1 z.2 *
      ((√(Dyadic.scale b.1*Dyadic.scale b.2)/(2*π):ℝ):ℂ) *
      integral (window (left P) (Joint.second P) u b)
        (angular v (Dyadic.scale b.1) (Dyadic.scale b.2) (j+1:ℕ))
        (step (Dyadic.scale b.1) (j+1:ℕ) P.D₁.q*z.1)
        (step (Dyadic.scale b.2) (j+1:ℕ) P.D₂.q*z.2) (Petersson.order (left P)) := by
  rw [modes,ProductPeriod.wave,if_neg hz]
  have ht := transform_stretch (firstPeriod P) (secondPeriod P) (j+1)
    (cut Dyadic.partition (Kernel.F (left P) (Joint.second P) u v (j+1)) b) z
  rw [log_all (left P) (Joint.second P) hu] at ht
  simp only [stretch,step_stretch (firstPeriod P),step_stretch (secondPeriod P)] at ht
  exact (congrArg (fun a => ProductPeriod.coeff (Gauss.data P.D₁) (Gauss.data P.D₂)
    (j+1) (v:ℤ) z.1 z.2 * a) ht.symm).trans (mul_assoc _ _ _).symm

theorem mode_data (h : Range (left P) (Joint.second P) v ξ)
    (hb : b ∈ grid (left P) (Joint.second P) v ξ j) (hu : 0 < u)
    {D₀ : ℕ → ℝ} (ha : amplitude (window (left P) (Joint.second P) u b) D₀) :
    Representation D₀ (K (left P))
      (angular v (Dyadic.scale b.1) (Dyadic.scale b.2) (j+1:ℕ))
      (step (Dyadic.scale b.1) (j+1:ℕ) P.D₁.q)
      (step (Dyadic.scale b.2) (j+1:ℕ) P.D₂.q) (modes P u v j b) := by
  refine ⟨by simp [modes,ProductPeriod.wave],?_⟩
  intro z hz
  refine ⟨_,_,_,ha,?_,log_mode P hu z hz⟩
  have hq := weight_gt (left P)
  have hk := zero_lt_one.trans hq
  have hu' := Real.rpow_le_rpow_of_exponent_le hq.le (show ξ ≤ 1 by linarith [h.small])
  rw [rpow_one] at hu'
  have top {a : ℝ} (ha : a ≤ K (left P)^2) :
      a*K (left P)^ξ ≤ K (left P)^3 :=
    (mul_le_mul ha hu' (by positivity) (by positivity)).trans_eq (by ring)
  have hs := (criterion h).mp hb
  simp only [drop,not_or,not_le] at hs
  have hm := Dyadic.scale_pos b.1
  have hn := Dyadic.scale_pos b.2
  have hf : √(Dyadic.scale b.1 * Dyadic.scale b.2) ≤ K (left P)^3 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by
      rw [sq]
      exact mul_le_mul (hs.1.le.trans (top (sizes h).1))
        (hs.2.1.le.trans (top (sizes h).2.1)) hn.le (by positivity)⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    ← coeff_stretch (firstPeriod P) (secondPeriod P) (j+1) v z]
  exact (mul_le_of_le_one_left (by positivity) (p_bound _ _ _ _ _)).trans
    ((div_le_self (by positivity) (by linarith [Real.two_le_pi])).trans hf)

end QuadraticTwists.Arithmetic.ProductTail
