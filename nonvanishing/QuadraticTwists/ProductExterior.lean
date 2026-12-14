import QuadraticTwists.ProductEliminate
import QuadraticTwists.Transition
import QuadraticTwists.RadialDirect

/-! # Transfer of the exterior bound to unequal periods, including equality -/
noncomputable section
namespace QuadraticTwists.Arithmetic.ProductTail
open Sieve Real Finset DoublePoisson Poisson ProductPeriod TraceError Frequency
open MixedTrace (firstPeriod secondPeriod)
open scoped Classical

variable (P : Pair) {u v j : ℕ} {b : ℤ × ℤ} {ξ η : ℝ}

theorem exterior_index (z : ℤ × ℤ) (hz : ((P.D₁.q*P.D₂.q*v:ℕ):ℤ) ≤ z.1*z.2) :
    let w := stretch (firstPeriod P) (secondPeriod P) z
    ((MixedTrace.Q P ^ 2*v:ℕ):ℤ) ≤ w.1*w.2 := by
  let i := firstPeriod P
  let e := secondPeriod P
  have hi : MixedTrace.Q P = i.copies * P.D₁.q := i.exact_period
  have he : MixedTrace.Q P = e.copies * P.D₂.q := e.exact_period
  have hx : MixedTrace.Q P ^ 2 = i.copies * e.copies * (P.D₁.q*P.D₂.q) := by
    rw [sq,← mul_mul_mul_comm i.copies P.D₁.q e.copies P.D₂.q,← hi,← he]
  dsimp only [stretch]
  rw [hx,mul_assoc (i.copies * e.copies),Nat.cast_mul,Nat.cast_mul,
    mul_mul_mul_comm (↑(firstPeriod P).copies : ℤ) z.1]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

theorem as_packet (j : ℕ) (b z : ℤ × ℤ) :
    modes P u v j b z = MixedTrace.wave P Dyadic.partition u v j b
      (stretch (firstPeriod P) (secondPeriod P) z) := by
  have h₀ : stretch (firstPeriod P) (secondPeriod P) 0 = 0 := by simp [stretch,Prod.ext_iff]
  have hz : stretch (firstPeriod P) (secondPeriod P) z = 0 ↔ z = 0 :=
    ⟨fun h => stretch_inj _ _ (h.trans h₀.symm),fun h => by rw [h,h₀]⟩
  simp only [MixedTrace.wave,packet,modes,ProductPeriod.wave,hz,coeff_stretch,transform_stretch]

theorem angular_upper (hr : Range (left P) (Joint.second P) v ξ)
    (hg : 2*ξ < η) (hc : (P.D₁.q:ℝ)*P.D₂.q*v ≤ K (left P)^(1-η))
    (hb : b ∈ grid (left P) (Joint.second P) v ξ j) :
    angular v (Dyadic.scale b.1) (Dyadic.scale b.2) (j+1:ℕ) ≤ 4*π*K (left P)^(3/2:ℝ) := by
  obtain ⟨X,Y,h,_,he,_,_⟩ := balanced (scales hr hg hc hb)
  rw [← he]
  exact (angle_bounds h).2.1.trans (mul_le_mul_of_nonneg_left (angle_bounds h).2.2 (by positivity))

theorem exterior_mode (H : MellinBounds.Inputs) {A : ℝ} (ha : 0 < A) :
    ∃ C k₀ : ℝ, 0 < C ∧ ∀ P : Pair, k₀ ≤ K (left P) →
      ∀ u v : ℕ, 0 < u → ∀ ξ η : ℝ, Range (left P) (Joint.second P) v ξ →
      2*ξ < η → (P.D₁.q:ℝ)*P.D₂.q*v ≤ K (left P)^(1-η) →
      ∀ j b, b ∈ grid (left P) (Joint.second P) v ξ j →
        ∀ z : ℤ × ℤ, ((P.D₁.q*P.D₂.q*v:ℕ):ℤ) ≤ z.1*z.2 →
          ‖modes P u v j b z‖ ≤ C*K (left P)^(-A) := by
  obtain ⟨C,k₀,hC,h⟩ := Transition.exterior_bound Radial.direct H A ha
  refine ⟨C,k₀,hC,?_⟩
  intro P hk u v hu ξ η hr hg hc j b hb z hz
  rw [as_packet]
  apply h (left P) (Joint.second P) hk rfl (firstPeriod P) (secondPeriod P)
    u v hu hr.hv j b _ _ (angular_upper P hr hg hc hb) _ (exterior_index P z hz)
  · have hv := hr.hv
    have hm := Dyadic.scale_pos b.1
    have hn := Dyadic.scale_pos b.2
    unfold angular; positivity
  · have ht := (criterion hr).mp hb
    simp only [drop,not_or,not_le] at ht
    have hp := weight_gt (left P)
    have hk' := zero_lt_one.trans hp
    have hu' := rpow_le_rpow_of_exponent_le hp.le (show ξ ≤ 1 by linarith [hr.small])
    rw [rpow_one] at hu'
    have top {a : ℝ} (ha : a ≤ K (left P)^2) : a*K (left P)^ξ ≤ K (left P)^3 :=
      (mul_le_mul ha hu' (by positivity) (by positivity)).trans_eq (by ring)
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [sq]
    exact mul_le_mul (ht.1.le.trans (top (sizes hr).1))
      (ht.2.1.le.trans (top (sizes hr).2.1)) (Dyadic.scale_pos _).le (by positivity)

end QuadraticTwists.Arithmetic.ProductTail
