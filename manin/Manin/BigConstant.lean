import Manin.BigEuler
import Manin.BigScale
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-! Proposition 11.1. The translated coefficient, the weighted simplex
mass and the exponential integral give the volume coefficient. Ratios
against the full volume retain just the normalized local integrals. -/

namespace Manin

open Filter Topology

variable {J Ω : Type*} [Fintype J]

noncomputable def bigLeading (ρ : J → ℝ) (I : Ω → ℝ) (ζ : J → Ω → ℝ) : ℝ :=
  (∏ j, ρ j) * ∏' v, bigEulerFactor I ζ v

noncomputable def bigConstant (a : ℝ) (ℓ ρ : J → ℝ) (I : Ω → ℝ) (ζ : J → Ω → ℝ) : ℝ :=
  (∏ j, ρ j / ℓ j) / (a * (Nat.factorial (Fintype.card J - 1) : ℝ)) *
    ∏' v, bigEulerFactor I ζ v

theorem big_constant_eq_leading (a : ℝ) (ℓ ρ : J → ℝ) (I : Ω → ℝ) (ζ : J → Ω → ℝ) :
    bigConstant a ℓ ρ I ζ = bigLeading ρ I ζ /
      (a * (Nat.factorial (Fintype.card J - 1) : ℝ) * ∏ j, ℓ j) := by
  rw [bigConstant,bigLeading,Finset.prod_div_distrib]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem big_constant_simplex (a : ℝ) (ℓ ρ : J → ℝ) (I : Ω → ℝ) (ζ : J → Ω → ℝ)
    {m : ℝ} (hm : m = 1 / ((Nat.factorial (Fintype.card J - 1) : ℝ) * ∏ j, ℓ j)) :
    bigLeading ρ I ζ * m * (1 / a) = bigConstant a ℓ ρ I ζ := by
  rw [big_constant_eq_leading,hm]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Supply the projected simplex mass with the index n used in
`big_simplex_mass`, and restore the full dimension n+1. -/
theorem big_volume_constant [Nonempty J] (a : ℝ) (ℓ ρ : J → ℝ) (I : Ω → ℝ) (ζ : J → Ω → ℝ)
    {V : ℝ → ℝ} {m : ℝ}
    (hm : m = 1 / ((Nat.factorial (Fintype.card J - 1) : ℝ) * ∏ j, ℓ j))
    (hV : Tendsto (fun B => V B / bigScale a (Fintype.card J - 1 + 1) B) atTop
      (𝓝 (bigLeading ρ I ζ * m * (1 / a)))) :
    Tendsto (fun B => V B / bigScale a (Fintype.card J) B) atTop
      (𝓝 (bigConstant a ℓ ρ I ζ)) := by
  rw [Nat.sub_add_cancel (show 1 ≤ Fintype.card J from Fintype.card_pos),
    big_constant_simplex a ℓ ρ I ζ hm] at hV
  exact hV

variable {a : ℝ} {ℓ ρ : J → ℝ} {I T : Ω → ℝ} {ζ : J → Ω → ℝ}
    (ha : 0 < a) (hℓ : ∀ j, 0 < ℓ j) (hρ : ∀ j, 0 < ρ j)
    (hI : ∀ v, 0 < I v) (hζ : ∀ j v, 0 < ζ j v)
    (hs : Summable fun v => ‖bigEulerFactor I ζ v - 1‖)

include ha hℓ hρ in
theorem big_prefactor_pos :
    0 < (∏ j, ρ j / ℓ j) / (a * (Nat.factorial (Fintype.card J - 1) : ℝ)) :=
  div_pos (Finset.prod_pos fun j _ => div_pos (hρ j) (hℓ j))
    (mul_pos ha (Nat.cast_pos.mpr (Nat.factorial_pos _)))

include ha hℓ hρ hI hζ hs in
theorem big_constant_pos : 0 < bigConstant a ℓ ρ I ζ :=
  mul_pos (big_prefactor_pos ha hℓ hρ) (big_euler_product hI hζ hs).2

include hI hζ hs in
theorem big_constant_tested (a : ℝ) (ℓ ρ : J → ℝ) (s : Finset Ω)
    (ht : ∀ v ∉ s, T v = I v) :
    bigConstant a ℓ ρ T ζ = bigConstant a ℓ ρ I ζ * ∏ v ∈ s, T v / I v := by
  unfold bigConstant
  rw [(big_euler_tested hI hζ hs s ht).tprod_eq,mul_assoc]

include ha hℓ hρ hI hζ hs in
theorem big_constant_comparison (ht : ∀ v, 0 < T v)
    (hs' : Summable fun v => ‖bigEulerFactor T ζ v - 1‖) :
    HasProd (fun v => T v / I v) (bigConstant a ℓ ρ T ζ / bigConstant a ℓ ρ I ζ) := by
  unfold bigConstant
  rw [mul_div_mul_left _ _ (big_prefactor_pos ha hℓ hρ).ne']
  exact big_euler_ratio hI hζ hs ht hs'

/- A finite-place test may vanish or change sign. Only the constant
test enters the nonvanishing argument. -/
include ha hℓ hρ hI hζ hs in
theorem big_local_ratio (s : Finset Ω) (ht : ∀ v ∉ s, T v = I v)
    {W V : ℝ → ℝ}
    (hW : Tendsto (fun B => W B / bigScale a (Fintype.card J) B) atTop
      (𝓝 (bigLeading ρ T ζ / (a * (Nat.factorial (Fintype.card J - 1) : ℝ) * ∏ j, ℓ j))))
    (hV : Tendsto (fun B => V B / bigScale a (Fintype.card J) B) atTop
      (𝓝 (bigLeading ρ I ζ / (a * (Nat.factorial (Fintype.card J - 1) : ℝ) * ∏ j, ℓ j)))) :
    Tendsto (fun B => W B / V B) atTop (𝓝 (∏ v ∈ s, T v / I v)) := by
  rw [← big_constant_eq_leading] at hW hV
  have hn := (big_constant_pos ha hℓ hρ hI hζ hs).ne'
  have h := hW.div hV hn
  rw [big_constant_tested hI hζ hs a ℓ ρ s ht,mul_comm (bigConstant a ℓ ρ I ζ),
    mul_div_cancel_right₀ _ hn] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
  exact div_div_div_cancel_right₀ (big_scale_pos a (Fintype.card J) hB).ne' _ _

end Manin
