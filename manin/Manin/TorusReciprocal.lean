import Manin.OrderRatio

/-! The reciprocal determinant factor at good places differs from one by
O(q⁻¹). The determinant only needs to be nonzero eventually. -/

namespace Manin

open Filter Topology Asymptotics

theorem torus_inverse_factor {q : ℕ → ℝ} {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hq : Tendsto (fun v => (q v)⁻¹) atTop (𝓝 0)) (hA : (Set.range A).Finite) :
    (fun v => ((1 - (q v)⁻¹ • A v).det)⁻¹ - 1) =O[atTop] (fun v => (q v)⁻¹) := by
  let r : ℕ → ℝ := fun v => (q v)⁻¹
  let D : ℕ → ℝ := fun v => (1 - r v • A v).det
  have hr : Tendsto r atTop (𝓝 0) := hq
  obtain ⟨hquad, htr⟩ := determinant_estimate hA hr
  have hid : r =O[atTop] r := isBigO_refl _ _
  have hr2 : (fun v => r v ^ 2) =O[atTop] r := by
    simpa only [pow_two, one_mul] using (hr.isBigO_one ℝ).mul hid
  have hlin : (fun v => (A v).trace * r v) =O[atTop] r := by
    simpa only [one_mul] using htr.mul hid
  have hD : (fun v => D v - 1) =O[atTop] r :=
    ((hquad.trans hr2).sub hlin).congr_left (fun v => by dsimp only [D]; ring)
  have ht : Tendsto D atTop (𝓝 1) := by
    simpa only [zero_add, sub_add_cancel] using (hD.trans_tendsto hr).add_const (1 : ℝ)
  have hi : (fun v => (D v)⁻¹) =O[atTop] (fun _ => (1 : ℝ)) :=
    (ht.inv₀ one_ne_zero).isBigO_one ℝ
  have hp : (fun v => (1 - D v) * (D v)⁻¹) =O[atTop] r := by
    simpa only [neg_sub, mul_one] using hD.neg_left.mul hi
  change (fun v => (D v)⁻¹ - 1) =O[atTop] r
  apply hp.congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [ht.eventually_ne one_ne_zero] with v hv
  simp only [sub_mul, one_mul, mul_inv_cancel₀ hv]

end Manin
