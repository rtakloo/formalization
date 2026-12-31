import Manin.PadicChart
import Manin.PadicNumerator

/-! Lemma 6.3. Use the normal coordinate x = pw and keep the remaining
coordinates fixed under the last digit translation. -/
namespace Manin
open MeasureTheory

variable {p m : ℕ} [Fact p.Prime] {D Y : Type*} [MeasurableSpace D] [MeasurableSpace Y]
    [MeasurableSpace ℤ_[p]] [OpensMeasurableSpace ℤ_[p]] [MeasurableAdd ℤ_[p]]
    {ν : Measure Y} {σ : Measure ℤ_[p]} [SFinite ν] [SFinite σ] [σ.IsAddLeftInvariant]
    {μ : Measure D} {U : Set D} {f : D → ℚ_[p]}
    {c : Y × ℤ_[p] → D} {L : D → Y × ℤ_[p]}

theorem padic_point_of_chart (h : PadicChart μ U ν σ c L) (B : Y → ℤ_[p] → ℤ_[p])
    (hb : ∀ y, PadicNumerator (B y)) {a : ZMod p} (ha : a ≠ 0)
    (h0 : ∀ y, PadicInt.toZMod (B y 0) = a)
    (hf : ∀ x ∈ U, f x =
      (B (L x).1 (p * (L x).2) : ℚ_[p]) / ((p : ℚ_[p]) * ((L x).2 : ℚ_[p])) ^ m) :
    PadicPoint μ f m U := by
  let w := fun x => padicNormalUnit (L x).2
  let b := fun x => B (L x).1 (p * (L x).2)
  have hw (x) (hx : x ∈ U) : (w x : ℤ_[p]) = (L x).2 := padic_normal_unit_eq (h.unit x hx)
  refine ⟨w,b,a,ha,?_,?_,padic_cell_measurable h,padic_chart_mass h,?_⟩
  · intro x hx
    exact (padic_numerator_residue (hb _) _).trans (h0 _)
  · intro x hx
    have hi : ((↑(w x)⁻¹ : ℤ_[p]) : ℚ_[p]) = (((L x).2 : ℚ_[p]))⁻¹ := by
      rw [← hw x hx]
      apply eq_inv_of_mul_eq_one_left
      rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
    rw [hf x hx, padicLeading, PadicInt.coe_mul,PadicInt.coe_pow,hi,mul_pow,inv_pow,
      div_mul_eq_div_div,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
    exact mul_right_comm _ _ _
  intro hm t
  let s := fun x => c ((L x).1,(L x).2 + (p : ℤ_[p]) ^ (m - 1))
  refine ⟨s,padic_chart_shift h hm t,?_⟩
  intro x hx _
  have hu : PadicInt.toZMod ((L x).2 + (p : ℤ_[p]) ^ (m - 1)) ≠ 0 := by
    rw [map_add,padic_shift_zero p hm,add_zero]
    exact h.unit x hx
  have hs : s x ∈ U := h.image ((L x).1,_) hu
  have he : L (s x) = ((L x).1,(L x).2 + (p : ℤ_[p]) ^ (m - 1)) :=
    h.left ((L x).1,_) hu
  refine ⟨hs,?_,?_⟩
  · apply Units.ext
    rw [hw (s x) hs,padicDigitShift_apply,hw x hx,he]
  · unfold b
    rw [he]
    exact padic_numerator_shift (hb _) (zero_lt_one.trans hm) _

end Manin
