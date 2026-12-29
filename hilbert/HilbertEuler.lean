import HilbertThreshold

/-! §28. Use the incomplete estimate at h/2 and a fixed bound on the
reciprocal of the deleted Euler product. No bound uniform in S is used. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Density
open Finset Filter Topology Real

theorem half_growth {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) :
    Tendsto (fun k => h k/2) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hh.eventually (eventually_ge_atTop (2*b))] with k hk
  linarith

theorem threshold_gap {h z t : ℕ → ℝ} (C : ℝ)
    (hh : Tendsto h atTop atTop) (hz : Tendsto z atTop atTop)
    (ht : ∀ᶠ k in atTop, 0 < t k) :
    ∀ᶠ k in atTop, C*(exp (-h k*z k)/t k) ≤ exp (-(h k/2)*z k)/t k := by
  filter_upwards [(half_growth hh).eventually (eventually_ge_atTop (max C 0)),
    hz.eventually (eventually_ge_atTop 1),ht] with k hk hk' htk
  have hc : C ≤ exp (h k/2*z k) := by
    have ha := (le_max_right C 0).trans hk
    have hb := (le_max_left C 0).trans hk
    nlinarith [add_one_le_exp (h k/2*z k)]
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ htk.le
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

variable {ι : Type*} [DecidableEq ι] {s : ℕ → Finset ι} {w M L : ℕ → ι → ℝ}
  {t z h H : ℕ → ℝ} {J : ℕ → ℕ} {θ B : ℝ}

theorem Raw.full (G : Raw s w M L t z (fun k => h k/2) H J θ B)
    (ht : 0 < θ) {b : ℝ}
    (hm : Tendsto (fun k => ∑ i ∈ s k, w k i) atTop (𝓝 b))
    (hh : Tendsto h atTop atTop) (F : ℕ → ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (euler : ∀ᶠ k in atTop, ∀ i ∈ s k, |L k i| ≤ C*|F k i|) :
    Moments.Lower (fun k => ∑ i ∈ s k, w k i *
      (if exp (-h k*z k)/t k < |F k i| then 1 else 0)) (B/2*θ/(1+θ)) := by
  intro p hp
  filter_upwards [G.lower ht hm p hp, threshold_gap C hh G.zgrow G.tpos, euler]
    with k hk hgap he
  refine hk.trans_le (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (G.nonneg k i hi))
  split
  next ha =>
    rw [if_pos]
    by_contra! hb
    exact (not_lt_of_ge ((he i hi).trans ((mul_le_mul_of_nonneg_left hb hc).trans hgap))) ha
  next => split <;> norm_num

/-- One fixed omitted set. All growth and moment estimates are taken with
the local approximant fixed. The exact indicator is recovered afterwards. -/
theorem full_harmonic {d I : ℕ → ι → ℝ} {A : ℕ → ℕ → ι → ℝ}
    (U : Cutoff s d I A) {b u : ℝ} (hu : 0 < u) {m B₀ : ℕ → ℝ}
    (hm : Tendsto m atTop (𝓝 b)) (hb : Tendsto B₀ atTop (𝓝 (2*b)))
    (mass : ∀ n, Tendsto (fun k => ∑ i ∈ s k, d k i * A n k i) atTop (𝓝 (m n)))
    (hh : Tendsto h atTop atTop) (F : ℕ → ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (euler : ∀ᶠ k in atTop, ∀ i ∈ s k, |L k i| ≤ C*|F k i|)
    (raw : ∀ θ : ℝ, 0 < θ → θ < u → ∀ n,
      ∃ M H J, Nonempty (Raw s (fun k i => d k i * A n k i) M L t z
        (fun k => h k/2) H J θ (B₀ n))) :
    Tendsto (fun k => ∑ i ∈ s k, d k i * I k i) atTop (𝓝 b) ∧
    Moments.Lower (fun k => ∑ i ∈ s k, d k i * I k i *
      (if exp (-h k*z k)/t k < |F k i| then 1 else 0)) (b*u/(1+u)) := by
  refine ⟨U.mass hm mass, U.event (fun k i => exp (-h k*z k)/t k < |F k i|) hu hb ?_⟩
  intro θ ht htu n
  obtain ⟨_,_,_,⟨G⟩⟩ := raw θ ht htu n
  exact G.full ht (mass n) hh F hc euler

end QuadraticTwists.Hilbert.Density
