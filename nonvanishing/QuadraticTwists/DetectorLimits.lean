import QuadraticTwists.DetectorDiagonal
import QuadraticTwists.CharacterMangoldt
import QuadraticTwists.CharacterPowers

/-! # The first two projection identities at the exponent used in §15

A bounded logarithmic sum with the nonprincipal product character
suffices for the off-diagonal term. Its proof uses the same additive
Möbius estimate as the mixed mollifier. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve Transfer TraceError Projection Real Finset Filter Topology MeasureTheory

theorem pair_windows (R : Pair) (d : MixedInput.AdditiveDavenport) :
    WindowMoments R.D₁ R.D₂ 0 := by
  obtain ⟨M,hm⟩ := MixedCharacter.mangoldt_bound R d
  obtain ⟨N,hn⟩ := MixedCharacter.remove_powers R
  apply window_limits
  apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := M+N)).div_atTop tendsto_log_atTop)
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (log_pos hx)]
  apply div_le_div_of_nonneg_right _ (log_pos hx).le
  have h := add_le_add (hm x hx.le) (hn x hx.le)
  unfold logPrefix
  exact (abs_sub _ _ |>.trans h) |>.trans' (by rw [sub_sub_cancel])

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

/-- The three entries of the detector Gram matrix for arbitrary
fixed local Hecke indices. No condition on the support is necessary. -/
theorem detector_products (R : ℕ → Pair) (E : PrimeEstimates)
    (H : Petersson.Inputs) (hh : SecondStart.Hecke) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (P : Finset ℕ) : DetectorProducts R P := by
  constructor
  · intro s hs
    have ht := gram_of_windows (left R) (R 0).D₁ (R 0).D₁ H hh hw
      (by norm_num : (1:ℝ)^2=1) (self_windows (R 0).D₁ E) s hs.1
    rw [one_mul] at ht
    exact ht.congr fun k => by
      rw [← h₁ k]
      rfl
  · intro s hs
    have ht := gram_of_windows (right R) (R 0).D₂ (R 0).D₂ H hh hw
      (by norm_num : (1:ℝ)^2=1) (self_windows (R 0).D₂ E) s hs.1
    rw [one_mul] at ht
    exact ht.congr fun k => by
      rw [← h₂ k]
      rfl
  · intro s hs
    have ht := gram_of_windows (left R) (R 0).D₁ (R 0).D₂ H hh hw
      (by norm_num : (0:ℝ)^2=0) (pair_windows (R 0) d) s hs.1
    rw [zero_mul] at ht
    exact ht.congr fun k => by
      rw [← h₁ k,← h₂ k]
      rfl

/-- Equations (14.1) and (14.2) for any fixed exponent in (0, 1/3), extended to each
continuous test. The harmonic weights are unnormalized. -/
theorem detector_limits (R : ℕ → Pair) (E : PrimeEstimates)
    (H : Petersson.Inputs) (hh : SecondStart.Hecke) (d : MixedInput.AdditiveDavenport)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (D : Ramanujan) (hω : ∀ k i, 0 < weight (R k).F i)
    (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) (G : Cube P → ℝ) (hc : Continuous G) :
    let M := ∫ z, G z ∂(Measure.pi fun _ : ↥P => satoTate)
    let f := fun k i => G (coords P hp D (R k).F i)
    let u := LeftU R
    let v := RightU R
    Tendsto (fun k => mean (R k).F fun i => f k i * u k i) atTop (𝓝 0) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * v k i) atTop (𝓝 0) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (u k i * u k i)) atTop (𝓝 (Projection.c*M)) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (v k i * v k i)) atTop (𝓝 (Projection.c*M)) ∧
    Tendsto (fun k => mean (R k).F fun i => f k i * (u k i * v k i)) atTop (𝓝 0) := by
  intro M f u v
  have h := detector_products R E H hh d hw h₁ h₂ P
  have hu := detected_square R P u h.uu
  have hv := detected_square R P v h.vv
  have ht := test_continuous (left R) H hw hω hh D P hp
  have hvu := ht u 0 (first_bounded (left R) u hω H hw hu)
    (fun s hs => by simpa only [ite_self] using detector_mean (left R) H hw s hs.1) G hc
  have hvv := ht v 0 (first_bounded (left R) v hω H hw hv)
    (fun s hs => by simpa only [ite_self] using detector_mean (right R) H hw s hs.1) G hc
  have hcr := ht _ 0 (product_bounded (left R) u v hω hu hv) h.uv G hc
  rw [zero_mul] at hvu hvv hcr
  exact ⟨hvu,hvv,ht _ Projection.c (product_bounded (left R) u u hω hu hu) h.uu G hc,
    ht _ Projection.c (product_bounded (left R) v v hω hv hv) h.vv G hc,hcr⟩

end QuadraticTwists.Arithmetic.Joint
