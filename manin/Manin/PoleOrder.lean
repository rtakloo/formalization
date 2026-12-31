import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.KrullDimension.Field

/-! Corollary 6.4. A fraction outside a one-dimensional normal
Noetherian local domain has a pole of strictly positive integral order. -/
namespace Manin

variable (R : Type*) [CommRing R] [IsDomain R]

theorem discrete_of_normal_dim_one [IsNoetherianRing R] [IsLocalRing R]
    [IsIntegrallyClosed R] (hd : ringKrullDim R = 1) : IsDiscreteValuationRing R := by
  have hn : ¬ IsField R := by
    intro h
    exact zero_ne_one ((ringKrullDim_eq_zero_of_isField h).symm.trans hd)
  have hk : Ring.KrullDimLE 1 R := by
    rw [Ring.KrullDimLE, Order.krullDimLE_iff, ← ringKrullDim, hd, Nat.cast_one]
  haveI : Ring.DimensionLEOne R :=
    ⟨fun {P} => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hk P⟩
  haveI : IsDedekindDomain R := {}
  have he : IsDedekindDomain R ↔ IsDiscreteValuationRing R :=
    (IsDiscreteValuationRing.TFAE R hn).out 2 0
  exact he.mp inferInstance

theorem pole_order_of_nonregular [IsDiscreteValuationRing R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] {f : K} (hf : f ∉ Set.range (algebraMap R K))
    {t : R} (ht : Irreducible t) :
    ∃ (m : ℕ) (u : Rˣ), 0 < m ∧ f * algebraMap R K t ^ m = algebraMap R K (u : R) := by
  have hne : f ≠ 0 := fun h => hf ⟨0, (map_zero _).trans h.symm⟩
  have hi := ((ValuationRing.valuation R K).val_le_one_or_val_inv_le_one f).resolve_left
    (fun h => hf ((ValuationRing.mem_integer_iff R K f).mp h))
  obtain ⟨a,ha⟩ := (ValuationRing.mem_integer_iff R K f⁻¹).mp hi
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hne (ha.symm.trans (map_zero _))
  obtain ⟨m,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 ht
  have he : f * algebraMap R K t ^ m = algebraMap R K (↑u⁻¹ : R) := by
    rw [map_mul, map_pow] at ha
    have h := congrArg (fun z => f * z * algebraMap R K (↑u⁻¹ : R)) ha
    calc
      _ = f * (algebraMap R K (u : R) * algebraMap R K t ^ m) *
          algebraMap R K (↑u⁻¹ : R) := by
        rw [show ∀ x y z w : K, x * (y * z) * w = x * z * (y * w) from by intros; ring,
          ← map_mul, Units.mul_inv, map_one, mul_one]
      _ = _ := h.trans (by simp only [mul_inv_cancel₀ hne, one_mul])
  refine ⟨m,u⁻¹,Nat.pos_of_ne_zero ?_,he⟩
  rintro rfl
  exact hf ⟨↑u⁻¹, by simpa only [pow_zero, mul_one] using he.symm⟩

end Manin
