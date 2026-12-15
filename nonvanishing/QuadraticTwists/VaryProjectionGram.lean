import QuadraticTwists.VaryProjectionScalar

/-! The full detector Gram matrix on every fixed local Hecke index. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset

theorem self_eq {X a b : ℝ} (hx : 1 < X) (D F : Twist)
    (hd : (D.q:ℝ) < X^a) (hf : (F.q:ℝ) < X^a) (l : Bool) (d : ℕ) :
    wm X D D (window X a b l) d = wm X F F (window X a b l) d := by
  apply sum_congr rfl
  intro p hp
  obtain ⟨h,hl,_⟩ := mem_filter.mp hp
  have hpr := (mem_filter.mp h).2
  have hlo : a ≤ time X p := by split at hl <;> linarith
  have hpp : X^a ≤ (p:ℝ) := by
    have hn : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
    rw [← log_le_log_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _) hn,
      Real.log_rpow (zero_lt_one.trans hx)]
    exact (le_div_iff₀ (log_pos hx)).mp hlo
  have unit (T : Twist) (ht : (T.q:ℝ) < X^a) : wt T T p = 1 / (p:ℝ) := by
    have hu := (ZMod.isUnit_iff_coprime p T.q).mpr (hpr.coprime_iff_not_dvd.mpr
      (fun hd => not_le.mpr (ht.trans_le hpp) (Nat.cast_le.mpr (Nat.le_of_dvd T.positive hd))))
    rw [wt,← sq,SecondStart.square_character,if_pos hu]
  rw [unit D hd,unit F hf]

theorem self_windows (J : ℕ → Instance) (E : PrimeEstimates)
    (hk : Tendsto (fun k => K (J k)) atTop atTop)
    (hi : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) :
    Windows (fun k => K (J k)^θ) (fun k => (J k).D) (fun k => (J k).D) 1 := by
  have hx := (tendsto_rpow_atTop hθ).comp hk
  have he (a b : ℝ) (ha : 0 < a) (l : Bool) (d : ℕ) :
      ∀ᶠ k in atTop, wm (K (J k)^θ) (J 0).D (J 0).D (window (K (J k)^θ) a b l) d =
        wm (K (J k)^θ) (J k).D (J k).D (window (K (J k)^θ) a b l) d := by
    filter_upwards [((tendsto_rpow_atTop ha).comp hx).eventually
      (eventually_gt_atTop ((J 0).D.q:ℝ)),hi.eventually_lt_const (mul_pos hθ ha)] with k h₀ h
    have ht := weight_gt (J k)
    have hn := zero_lt_one.trans ht
    refine self_eq (one_lt_rpow ht hθ) _ _ h₀ ?_ _ _
    rw [← Real.rpow_mul hn.le,← log_lt_log_iff (Nat.cast_pos.mpr (J k).D.positive)
      (by positivity),Real.log_rpow hn]
    exact (div_lt_iff₀ (log_pos ht)).mp h
  have hf := Joint.self_windows (J 0).D E
  constructor <;> intro a b ha hab hb l
  · exact ((hf.zero a b ha hab hb l).comp hx).congr' (he a b ha l 0)
  · exact ((hf.one a b ha hab hb l).comp hx).congr' (he a b ha l 1)
  · exact ((hf.two a b ha hab hb l).comp hx).congr' (he a b ha l 2)

variable (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (sw : SW) {A : ℝ} (hA : 0 < A)
    (hk : Tendsto (fun k => K (left R k)) atTop atTop)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left R k)))^A)
include sw hA hk hi hj hq

theorem cross_windows {θ : ℝ} (hθ : 0 < θ) :
    Windows (fun k => K (left R k)^θ) (fun k => (R k).D₁) (fun k => (R k).D₂) 0 := by
  constructor <;> intro a b ha hab hb l <;> rw [zero_mul] <;>
    exact short_windows R P hp sw hA hθ hk hi hj hq ha hab hb l _

variable [dl : DetectorLength]

theorem detector_products (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke) :
    DetectorProducts R P := by
  have ht : 0 < dl.a := dl.pos
  constructor
  · intro s hs
    have h := gram_of_windows (left R) _ _ H hh hk (by norm_num : (1:ℝ)^2=1)
      (self_windows (left R) E hk hi ht) s hs.1
    rw [one_mul] at h
    exact h
  · intro s hs
    have h := gram_of_windows (right R) _ _ H hh hk (by norm_num : (1:ℝ)^2=1)
      (self_windows (right R) E hk hj ht) s hs.1
    rw [one_mul] at h
    exact h
  · intro s hs
    have h := gram_of_windows (left R) _ _ H hh hk (by norm_num : (0:ℝ)^2=0)
      (cross_windows R P hp sw hA hk hi hj hq ht) s hs.1
    rw [zero_mul] at h
    exact h

end QuadraticTwists.Arithmetic.Joint.VaryProjection
