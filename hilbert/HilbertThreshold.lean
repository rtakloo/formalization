import HilbertTypical

/-! §28. Build the fixed-test Estimates from the two raw bounds (typ),
the boundary strip approximation, and the moments. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Density
open Finset Filter Topology Real
variable {ι : Type*}

def radius (h z : ℕ → ℝ) (k : ℕ) := min (h k / 4) (z k)

theorem radius_growth {h z : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    (hz : Tendsto z atTop atTop) : Tendsto (radius h z) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hh.eventually (eventually_ge_atTop (4*b)),
    hz.eventually (eventually_ge_atTop b)] with k h1 h2
  exact le_min (by linarith) h2

theorem radius_bounds {h z : ℕ → ℝ} {J : ℕ → ℕ}
    (hh : Tendsto h atTop atTop) (hz : Tendsto z atTop atTop)
    (hj : ∀ᶠ k in atTop, z k^4 ≤ (J k : ℝ)) :
    ∀ᶠ k in atTop, 2 * radius h z k + 1 ≤ h k ∧
      2*(radius h z k*z k) ≤ (J k : ℝ) := by
  filter_upwards [hh.eventually (eventually_ge_atTop 2),
    hz.eventually (eventually_ge_atTop 2),hj] with k h1 h2 h3
  constructor
  · unfold radius
    linarith [min_le_left (h k/4) (z k)]
  · have hl : 2 ≤ z k^2 := by nlinarith
    have hr : radius h z k*z k ≤ z k*z k :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
    nlinarith only [hr, h3, mul_le_mul_of_nonneg_right hl (sq_nonneg (z k))]

/-- The fixed-test analytic inputs. M is the sharp mollifier and m its
smooth replacement. L is the incomplete central value. The smoothing can
depend on η and the constants in (typ) may depend on that choice. -/
structure Raw (s : ℕ → Finset ι) (w M L : ℕ → ι → ℝ)
    (t z h H : ℕ → ℝ) (J : ℕ → ℕ) (θ B : ℝ) where
  c : ℝ
  pos : 0 < c
  large : ∀ᶠ k in atTop, c*t k^2 ≤ H k
  tpos : ∀ᶠ k in atTop, 0 < t k
  zgrow : Tendsto z atTop atTop
  hgrow : Tendsto h atTop atTop
  degree : ∀ᶠ k in atTop, z k^4 ≤ (J k : ℝ)
  nonneg : ∀ k, ∀ i ∈ s k, 0 ≤ w k i
  first : Tendsto (fun k => ∑ i ∈ s k, w k i*(M k i*L k i/H k)) atTop (𝓝 B)
  second : Tendsto (fun k => ∑ i ∈ s k, w k i*(M k i*L k i/H k)^2)
    atTop (𝓝 (2*B*(1+θ)/θ))
  smooth : ∀ η : ℝ, 0 < η → ∃ (m S : ℕ → ι → ℝ) (C D : ℝ),
    (∀ᶠ k in atTop, ∑ i ∈ s k, w k i * (M k i*L k i/H k - m k i*L k i/H k)^2 ≤ η^2) ∧
    (∀ᶠ k in atTop, ∑ i ∈ s k, w k i * S k i^2 ≤ C * z k^2) ∧
    (∀ᶠ k in atTop, ∑ i ∈ s k, w k i * (m k i * QuadraticTwists.Typical.amp (J k) (S k i))^2
      ≤ D * t k^6 * z k^16)

variable {s : ℕ → Finset ι} {w M L : ℕ → ι → ℝ}
  {t z h H : ℕ → ℝ} {J : ℕ → ℕ} {θ B : ℝ}

def Raw.estimates (G : Raw s w M L t z h H J θ B) :
    Estimates s w (fun k i => exp (-h k*z k)/t k < |L k i|) θ B where
  x k i := M k i*L k i/H k
  nonneg := G.nonneg
  first := G.first
  second := G.second
  smooth := by
    intro η hη
    obtain ⟨m,S,C,D,hd,hp,hq⟩ := G.smooth η hη
    let F := fun k i => m k i * QuadraticTwists.Typical.amp (J k) (S k i)
    have hr := radius_growth G.hgrow G.zgrow
    have hm := typ_moments (F := F) G.nonneg G.zgrow hr G.tpos hp hq
    refine ⟨fun k i => m k i*L k i/H k, fun k i => S k i/(radius h z k*z k),
      fun k i => F k i/(z k^2*(t k^3*z k^8)), hd, hm.1, hm.2, ?_⟩
    have he := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 10).comp G.zgrow).div_const G.c
    rw [zero_div] at he
    filter_upwards [G.large,G.tpos,G.zgrow.eventually (eventually_gt_atTop 0),
      hr.eventually (eventually_gt_atTop 0),radius_bounds G.hgrow G.zgrow G.degree,
      he.eventually_lt_const hη] with k hk ht hz hrk hb he'
    intro i _ hmiss hS hF
    exact (typical_point hz ht G.pos hrk hb.1 hb.2 hk (le_of_not_gt hmiss) hS hF).trans he'.le

theorem Raw.lower [DecidableEq ι] (G : Raw s w M L t z h H J θ B) (ht : 0 < θ)
    {b : ℝ} (hm : Tendsto (fun k => ∑ i ∈ s k, w k i) atTop (𝓝 b)) :
    Moments.Lower (fun k => ∑ i ∈ s k, w k i * (if exp (-h k*z k)/t k < |L k i| then 1 else 0))
      (B/2*θ/(1+θ)) := G.estimates.bound ht hm

end QuadraticTwists.Hilbert.Density
