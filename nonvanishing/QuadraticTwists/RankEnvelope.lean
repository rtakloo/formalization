import QuadraticTwists.RankUniform
import QuadraticTwists.DyadicTail

/-!
# The differentiated kernel inside a discarded window

The pointwise bound of `DyadicTail.entry` for the two differentiated
weights.  The envelope of `RankUniform` replaces the one of the smooth
weight, so the bound carries the factor `x^(-1/T) y^(-1/T)` the residue
polynomial leaves at the origin; everything else is the §5 computation,
the radial modulus of the Bessel factor and the gain of a discarded
window.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankEnvelope
open Real Filter Arithmetic.DyadicTail
open Petersson (bessel order order_eq)
open Arithmetic.RankUniform
open Arithmetic.Joint.LogTilt.RankProfile

variable {I : Instance} {j l : ℕ} {x y S C M ξ R : ℝ}

/-- **The envelope at a scaled argument.**  An index at least one only
helps, and the small power at the origin is kept in the first
coordinate. -/
theorem envelope (hu : 1 ≤ y) (hx : 0 < x) (hTI : 1 ≤ T I)
    (hT : Sieve.K I * (I.D.q:ℝ) ≤ S) (hC : 0 ≤ C) (hm : 0 < M) (h : Decay I j C M) :
    |RankKernel.V I j (y*x)| ≤ C * x^(-(1/T I)) * radial S x * (1+x/S)^(-M) := by
  have hk := zero_lt_one.trans (Sieve.weight_gt I)
  have hq : (0:ℝ) < (I.D.q:ℝ) := by exact_mod_cast I.D.positive
  have ht : (0:ℝ) < Sieve.K I * (I.D.q:ℝ) := by positivity
  have ht' := ht.trans_le hT
  have hu' := zero_lt_one.trans_le hu
  have hT0 : (0:ℝ) < T I := by linarith
  have hyx : 0 < y*x := by positivity
  have hxle : x ≤ y*x := le_mul_of_one_le_left hx.le hu
  have hx' : x / S ≤ y*x/(Sieve.K I * (I.D.q:ℝ)) :=
    (div_le_div_of_nonneg_left hx.le ht hT).trans
      (div_le_div_of_nonneg_right hxle ht.le)
  have hneg : -(1/T I) ≤ 0 := by
    rw [neg_nonpos]
    positivity
  have hpow : (y*x)^(-(1/T I)) ≤ x^(-(1/T I)) := Real.rpow_le_rpow_of_nonpos hx hxle hneg
  have henv : (1+(y*x)/(Sieve.K I * (I.D.q:ℝ)))^(-(M+2)) ≤ (1+x/S)^(-(M+2)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add_left hx' 1) (by linarith)
  have hsplit : (1+x/S)^(-(M+2)) = radial S x * (1+x/S)^(-M) := by
    rw [show -(M+2) = -(2:ℝ) + -M by ring, Real.rpow_add (by positivity),
      Real.rpow_neg (by positivity : (0:ℝ) ≤ 1+x/S), Real.rpow_two, radial,
      Set.indicator_of_mem (show x ∈ Set.Ioi 0 from hx), profile, one_div]
  calc |RankKernel.V I j (y*x)|
      ≤ C * (y*x)^(-(1/T I)) * (1+(y*x)/(Sieve.K I * (I.D.q:ℝ)))^(-(M+2)) := h _ hyx
    _ ≤ C * x^(-(1/T I)) * (1+x/S)^(-(M+2)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) henv
          (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = C * x^(-(1/T I)) * radial S x * (1+x/S)^(-M) := by
        rw [hsplit]; ring

/-- **The differentiated kernel inside a discarded window.**  The §5
bound of `DyadicTail.entry`, with the small power of the origin on each
coordinate. -/
theorem entry {u v : ℕ} (hu : 1 ≤ (u:ℝ)) (hv : 0 < v) (hk : 4 ≤ Sieve.K I)
    (hTI : 1 ≤ T I) (hS : Sieve.K I * (I.D.q:ℝ) ≤ S) (hS0 : 0 < S) (hC : 0 ≤ C)
    (hR : 0 < R) (hξ : 0 < ξ) (hpw : (1/2:ℝ)^(Sieve.K I-3) ≤ Sieve.K I^(-R))
    (hleft : Decay I j C (R/ξ)) (hright : Decay I l C (R/ξ))
    (hx : 0 < x) (hy : 0 < y) (k : ℕ) (hd : Discard I v S ξ x y k) :
    ‖RankKernel.F I j l u v (k+1) (x,y)‖ ≤
      (C^2 * (x^(-(1/T I)) * y^(-(1/T I))) * product S (x,y) * Sieve.K I^(-R) / √(x*y))
        * Petersson.diff (heightR I v x y) k := by
  have hm : 0 < R/ξ := div_pos hR hξ
  have h₁ := envelope hu hx hTI hS hC hm hleft
  have h₂ := envelope (le_refl (1:ℝ)) hy hTI hS hC hm hright
  rw [one_mul] at h₂
  have h₃ := radial_modulus I hk hv hx hy k
  rw [RankKernel.F,if_pos ⟨hx,hy⟩,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_mul]
  have hs := Real.sqrt_nonneg (x*y)
  have h₄ := mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
  apply (mul_le_mul (div_le_div_of_nonneg_right h₄ hs) h₃ (abs_nonneg _)
    (div_nonneg ((by positivity : (0:ℝ) ≤ |RankKernel.V I j (u*x)| *
      |RankKernel.V I l y|).trans h₄) hs)).trans
  have hg := discard_gain I v hk hx hy hS0 hR hξ hpw k hd
  have hn : 0 ≤ product S (x,y) := mul_nonneg (radial_nonneg _ _) (radial_nonneg _ _)
  have hn' : 0 ≤ Petersson.diff (heightR I v x y) k := by
    have hh := heightR_pos I hv hx hy
    rw [Petersson.diff_eq hh]
    positivity
  have hxp : (0:ℝ) ≤ x^(-(1/T I)) := Real.rpow_nonneg hx.le _
  have hyp : (0:ℝ) ≤ y^(-(1/T I)) := Real.rpow_nonneg hy.le _
  apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ C^2 *
      (x^(-(1/T I)) * y^(-(1/T I))) * product S (x,y))) hs) hn')
  simp only [product]
  exact le_of_eq (by ring)

end QuadraticTwists.Arithmetic.RankEnvelope