import Manin.PadicScale

/-! §6. A measurable inverse to the normal coordinate scaling, set to
zero away from the residue disk where division is integral. -/

namespace Manin

noncomputable def padicUnscale (p : ℕ) [Fact p.Prime] : ℤ_[p] → ℤ_[p] :=
  Function.extend (fun w : ℤ_[p] => p * w) id (fun _ => 0)

variable {p : ℕ} [Fact p.Prime]

theorem padicUnscale_mul (w : ℤ_[p]) : padicUnscale p (p * w) = w := by
  have hi : Function.Injective (fun w : ℤ_[p] => p * w) :=
    fun _ _ h => mul_left_cancel₀ (PadicInt.prime_p (p := p)).ne_zero h
  exact hi.extend_apply id (fun _ => 0) w

theorem mul_padicUnscale {x : ℤ_[p]} (hx : PadicInt.toZMod x = 0) :
    (p : ℤ_[p]) * padicUnscale p x = x := by
  have h : x ∈ Set.range (fun w : ℤ_[p] => p * w) := by
    rw [padic_scale_range]
    exact hx
  obtain ⟨w, rfl⟩ := h
  rw [padicUnscale_mul]

theorem padicUnscale_of_nonzero_residue {x : ℤ_[p]} (hx : PadicInt.toZMod x ≠ 0) :
    padicUnscale p x = 0 := by
  have h : x ∉ Set.range (fun w : ℤ_[p] => p * w) := by
    rw [padic_scale_range]
    exact hx
  exact Function.extend_apply' id (fun _ => 0) x h

theorem padicUnscale_measurable (p : ℕ) [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] : Measurable (padicUnscale p) :=
  (padic_scale_embedding p).measurable_extend measurable_id measurable_const

end Manin
