import Mathlib

/-!
# §26, TeX 5975–5988. Constant terms of the two special cells

Write D for √D of the manuscript and A for c_k g_k². Z regularizes the
zeta factor by multiplying it by s. The derivative parameters z and b
are scaled by the zeta residue and D respectively. In particular b is
not a logarithmic derivative. The limits here are local in the Mellin
variable and involve no interchange of orbit summation and truncation.
-/

noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter
open scoped Topology

/-- Normalized polar subtraction for one Mellin transform. -/
def ttMellinFinite (Z R P H : ℂ → ℂ) (D S A : ℂ) (s : ℂ) : ℂ :=
  (Z s * R s * P s * H s / s - Z 0 * R 0 * P 0 * H 0 / s) / (D * S * A)

/-- Product differentiation before specializing the four factors. -/
theorem tt_mellin_finite_limit {Z R P H : ℂ → ℂ} {z r p h : ℂ}
    (D S A : ℂ) (hZ : HasDerivAt Z z 0) (hR : HasDerivAt R r 0)
    (hP : HasDerivAt P p 0) (hH : HasDerivAt H h 0) :
    Tendsto (ttMellinFinite Z R P H D S A) (𝓝[≠] 0)
      (𝓝 ((((z * R 0 + Z 0 * r) * P 0 + Z 0 * R 0 * p) * H 0 +
        Z 0 * R 0 * P 0 * h) / (D * S * A))) := by
  have ht := (hasDerivAt_iff_tendsto_slope.mp (((hZ.mul hR).mul hP).mul hH)).div_const
    (D * S * A)
  refine ht.congr' (Eventually.of_forall fun s => ?_)
  simp only [slope_def_field, Pi.mul_apply, sub_zero, sub_div, ttMellinFinite]

/-- The normalized additive constant of one cell. -/
def ttCellOffset (σ B z e b c : ℂ) : ℂ :=
  σ * ((z + e) * B + (b + c) / 2)

/-- H and G have the same bad value at zero but independent derivatives.
The common sign is in the archimedean factor. -/
theorem tt_mellin_cell_limit {Z R P H G : ℂ → ℂ}
    {D S A σ B z e b c : ℂ} {K m : ℝ} {τ : ℂ}
    (hD : D ≠ 0) (hS : S ≠ 0) (hA : A ≠ 0)
    (hZ : HasDerivAt Z (Z 0 * z) 0)
    (hR : HasDerivAt R (R 0 * ((Real.log K : ℂ) + e)) 0) (r0 : R 0 = A * σ)
    (hP : HasDerivAt P (-(Real.log m : ℂ) / 2 * P 0) 0) (p0 : P 0 = τ / (√m : ℝ))
    (hH : HasDerivAt H (D * b) 0) (hh : H 0 = D * B)
    (hG : HasDerivAt G (D * c) 0) (hg : G 0 = D * B) :
    Tendsto (fun s => ttMellinFinite Z R P H D S A s + ttMellinFinite Z R P G D S A s)
      (𝓝[≠] 0) (𝓝 (2 * (Z 0 / S) * (τ / (√m : ℝ)) *
        (σ * B * ((Real.log K : ℂ) - (Real.log m : ℂ) / 2) + ttCellOffset σ B z e b c))) := by
  have ht := (tt_mellin_finite_limit D S A hZ hR hP hH).add
    (tt_mellin_finite_limit D S A hZ hR hP hG)
  suffices alg : ∀ u : ℂ,
      (((Z 0 * z * (A * σ) + Z 0 * (A * σ * ((Real.log K : ℂ) + e))) * u +
         Z 0 * (A * σ) * (-(Real.log m : ℂ) / 2 * u)) * (D * B) +
         Z 0 * (A * σ) * u * (D * b)) / (D * S * A) +
      (((Z 0 * z * (A * σ) + Z 0 * (A * σ * ((Real.log K : ℂ) + e))) * u +
         Z 0 * (A * σ) * (-(Real.log m : ℂ) / 2 * u)) * (D * B) +
         Z 0 * (A * σ) * u * (D * c)) / (D * S * A) =
       2 * (Z 0 / S) * u *
        (σ * B * ((Real.log K : ℂ) - (Real.log m : ℂ) / 2) + ttCellOffset σ B z e b c) by
    rw [r0, hh, hg, alg, p0] at ht
    exact ht
  intro u
  unfold ttCellOffset
  field_simp
  ring

/-- Uniform in the archimedean error as long as it is bounded by E.
The right hand side involves no divisor polynomial or ideal parameter. -/
theorem tt_cell_offset_bound (σ B z e b c : ℂ) {E : ℝ} (he : ‖e‖ ≤ E) :
    ‖ttCellOffset σ B z e b c‖ ≤
      ‖σ‖ * ((‖z‖ + E) * ‖B‖ + (‖b‖ + ‖c‖) / 2) := by
  unfold ttCellOffset
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul, norm_div, Complex.norm_ofNat]
  exact add_le_add (mul_le_mul_of_nonneg_right
    ((norm_add_le _ _).trans (add_le_add_left he _)) (norm_nonneg _))
    (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num))

/-- Both special cells with the common TT division. The explicit constant
allows separate derivatives of the four bad products. Even when W = 0
the derivatives d and f in the Weyl cell still contribute. -/
theorem tt_singular_constant {Z R Rw P H G Hw Gw : ℂ → ℂ}
    {D S A ε B W z e ew b c d f : ℂ} {K m E : ℝ} {τ : ℂ}
    (hD : D ≠ 0) (hS : S ≠ 0) (hA : A ≠ 0)
    (hZ : HasDerivAt Z (Z 0 * z) 0)
    (hR : HasDerivAt R (R 0 * ((Real.log K : ℂ) + e)) 0) (r0 : R 0 = A)
    (hRw : HasDerivAt Rw (Rw 0 * ((Real.log K : ℂ) + ew)) 0) (rw0 : Rw 0 = A * ε)
    (he : ‖e‖ ≤ E) (hew : ‖ew‖ ≤ E) (hε : ‖ε‖ = 1)
    (hP : HasDerivAt P (-(Real.log m : ℂ) / 2 * P 0) 0) (p0 : P 0 = τ / (√m : ℝ))
    (hH : HasDerivAt H (D * b) 0) (hh : H 0 = D * B)
    (hG : HasDerivAt G (D * c) 0) (hg : G 0 = D * B)
    (hHw : HasDerivAt Hw (D * d) 0) (hhw : Hw 0 = D * W)
    (hGw : HasDerivAt Gw (D * f) 0) (hgw : Gw 0 = D * W) :
    let C := ttCellOffset 1 B z e b c + ttCellOffset ε W z ew d f
    ‖C‖ ≤ (‖z‖ + E) * (‖B‖ + ‖W‖) + (‖b‖ + ‖c‖ + ‖d‖ + ‖f‖) / 2 ∧
    Tendsto (fun s =>
      (ttMellinFinite Z R P H D S A s + ttMellinFinite Z R P G D S A s) +
      (ttMellinFinite Z Rw P Hw D S A s + ttMellinFinite Z Rw P Gw D S A s))
      (𝓝[≠] 0) (𝓝 (2 * (Z 0 / S) * (τ / (√m : ℝ)) *
        ((B + ε * W) * ((Real.log K : ℂ) - (Real.log m : ℂ) / 2) + C))) := by
  dsimp only
  constructor
  · refine (norm_add_le _ _).trans ((add_le_add (tt_cell_offset_bound 1 B z e b c he)
      (tt_cell_offset_bound ε W z ew d f hew)).trans ?_)
    rw [norm_one, hε]
    exact le_of_eq (by ring)
  · have h1 := tt_mellin_cell_limit hD hS hA hZ hR (r0.trans (mul_one A).symm)
      hP p0 hH hh hG hg
    have hw := tt_mellin_cell_limit hD hS hA hZ hRw rw0 hP p0 hHw hhw hGw hgw
    convert h1.add hw using 2
    ring

end QuadraticTwists.Hilbert.Hecke
