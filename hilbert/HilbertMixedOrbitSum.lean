import HilbertMixedGeometricMain

/-! §25. Separate the identity and Weyl terms from the regular orbit sum. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open scoped Classical

theorem mixed_orbit_sum {F : Type} [Field F] (f : Option F → ℂ)
    (hs : Summable fun t : Fˣ => f (some (t:F))) :
    HasSum f (f none + f (some 0) + ∑' t : Fˣ, f (some (t:F))) := by
  let g := fun x : Option F => if x = none ∨ x = some 0 then (0:ℂ) else f x
  have hi : Function.Injective (fun t : Fˣ => some (t:F)) :=
    fun _ _ h => Units.ext (Option.some.inj h)
  have hg : HasSum g (∑' t : Fˣ, f (some (t:F))) := by
    refine (hi.hasSum_iff (f := g) ?_).mp ?_
    · intro x hx
      cases x with
      | none => simp [g]
      | some a =>
        by_cases ha : a = 0
        · simp [g,ha]
        exact (hx ⟨Units.mk0 a ha,rfl⟩).elim
    · simpa [Function.comp_def,g] using hs.hasSum
  have h := ((hasSum_ite_eq none (f none)).add (hasSum_ite_eq (some 0) (f (some 0)))).add hg
  convert h using 1
  funext x
  cases x with
  | none => simp [g]
  | some a => by_cases ha : a = 0 <;> simp [g,ha]

end QuadraticTwists.Hilbert.Hecke
