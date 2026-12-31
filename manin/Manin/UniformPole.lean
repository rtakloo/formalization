import Manin.PoleOrder

/-! The exponent in the pole equation can be chosen before the local parameter. -/
namespace Manin

theorem pole_order_all_parameters (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {f : K} (hf : f ∉ Set.range (algebraMap R K)) :
    ∃ m : ℕ, 0 < m ∧ ∀ t : R, Irreducible t → ∃ u : Rˣ,
      f * algebraMap R K t ^ m = algebraMap R K (u : R) := by
  obtain ⟨s,hs⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨m,u,hm,he⟩ := pole_order_of_nonregular R hf hs
  refine ⟨m,hm,?_⟩
  intro t ht
  obtain ⟨v,rfl⟩ := IsDiscreteValuationRing.associated_of_irreducible R hs ht
  refine ⟨u * v ^ m, ?_⟩
  rw [map_mul, mul_pow, ← mul_assoc, he, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]

end Manin
