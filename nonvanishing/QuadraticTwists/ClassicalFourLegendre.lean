import QuadraticTwists.ClassicalFourEnergy

/-! # Legendre equation to the oscillator in Lemma 4.1
The input is exactly the differential equation and midpoint data of
Balkanova–Frolenkov (Corollary 5.2 and Lemmas 5.4, 5.8),
with twice differentiability on the open interval.
-/
noncomputable section
namespace QuadraticTwists.ClassicalFour
open Real Set

structure Legendre (k A : ℝ) (φ : ℝ → ℝ) : Prop where
  first : ∀ z ∈ Ioo 0 1, HasDerivAt φ (deriv φ z) z
  second : ∀ z ∈ Ioo 0 1, HasDerivAt (deriv φ) (deriv (deriv φ) z) z
  ode : ∀ z ∈ Ioo 0 1, z*(1-z)*deriv (deriv φ) z + (1-2*z)*deriv φ z + k*(k-1)*φ z = 0
  center : φ (1/2) = A
  rest : deriv φ (1/2) = 0

def z (x : ℝ) := (1-cos x)/2
def g (x : ℝ) := √(sin x)
def g' (x : ℝ) := cotangent x / 2 * g x
def u (φ : ℝ → ℝ) (x : ℝ) := φ (z x)
def u' (φ : ℝ → ℝ) (x : ℝ) := deriv φ (z x) * (sin x / 2)
def w (φ : ℝ → ℝ) (x : ℝ) := g x * u φ x
def v (φ : ℝ → ℝ) (x : ℝ) := g' x * u φ x + g x * u' φ x

variable {x k A : ℝ} {φ : ℝ → ℝ}

theorem z_range (hx : x ∈ Ioo 0 π) : z x ∈ Ioo 0 1 := by
  have hs := sin_pos_of_mem_Ioo hx
  unfold z
  constructor <;> nlinarith [sin_sq_add_cos_sq x, sq_pos_of_pos hs]

theorem d_z (x : ℝ) : HasDerivAt z (sin x/2) x := by
  convert ((hasDerivAt_cos x).const_sub 1).div_const 2 using 1
  ring

theorem d_g (hx : x ∈ Ioo 0 π) : HasDerivAt g (g' x) x := by
  have hs := sin_pos_of_mem_Ioo hx
  convert (hasDerivAt_sin x).sqrt hs.ne' using 1
  unfold g' g cotangent
  field_simp
  linear_combination 2 * cos x * (sq_sqrt hs.le)

theorem d_g' (hx : x ∈ Ioo 0 π) :
    HasDerivAt g' ((-1/4 - 1/(4*sin x ^2))*g x) x := by
  have hs := sin_pos_of_mem_Ioo hx
  convert ((d_cot hx).div_const 2).mul (d_g hx) using 1
  unfold g' cotangent
  field_simp
  linear_combination -32 * g x * sin x ^ 4 * (sin_sq_add_cos_sq x)

theorem d_u (h : Legendre k A φ) (hx : x ∈ Ioo 0 π) :
    HasDerivAt (u φ) (u' φ x) x :=
  (h.first _ (z_range hx)).comp x (d_z x)

theorem d_u' (h : Legendre k A φ) (hx : x ∈ Ioo 0 π) :
    HasDerivAt (u' φ) (-cotangent x*u' φ x - k*(k-1)*u φ x) x := by
  have hs := sin_pos_of_mem_Ioo hx
  have he := h.ode _ (z_range hx)
  rw [show z x*(1-z x) = sin x ^ 2 /4 by unfold z; nlinarith [sin_sq_add_cos_sq x],
    show 1-2*z x = cos x by unfold z; ring] at he
  convert ((h.second _ (z_range hx)).comp x (d_z x)).mul ((hasDerivAt_sin x).div_const 2) using 1
  unfold u u' cotangent
  field_simp
  linear_combination -16 * sin x * he

theorem to_oscillator (h : Legendre k A φ) : Oscillator (k-1/2) A (w φ) (v φ) where
  dw _ hx := (d_g hx).mul (d_u h hx)
  dv x hx := by
    convert ((d_g' hx).mul (d_u h hx)).add ((d_g hx).mul (d_u' h hx)) using 1
    unfold potential w g'
    ring
  center := by simp [w,g,u,z,← one_div,h.center]
  rest := by simp [v,g',cotangent,u',z,← one_div,h.rest]

theorem legendre_error (h : Legendre k A φ) (hk : 1/2 < k) (hx : x ∈ Ioo 0 π) :
    |√(sin x) * φ ((1-cos x)/2) - A * cos ((k-1/2)*(x-π/2))| ≤
    |A|/(4*(k-1/2)*sin x) :=
  wave_error (to_oscillator h) (sub_pos.mpr hk) hx

end QuadraticTwists.ClassicalFour
