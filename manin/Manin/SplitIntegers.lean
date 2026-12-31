import Mathlib.NumberTheory.NumberField.FinitePlaces
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! Lemma 6.3. Identify the integer subrings under the isometry. -/
namespace Manin
open IsDedekindDomain
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    {v : HeightOneSpectrum (𝓞 K)} {e : ℚ_[p] ≃+* v.adicCompletion K}

theorem split_integer_iff (he : Isometry e) (x : ℚ_[p]) :
    e x ∈ v.adicCompletionIntegers K ↔ ‖x‖ ≤ 1 := by
  have hn := he.dist_eq x 0
  rw [map_zero,dist_zero_right,dist_zero_right] at hn
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← Valued.toNormedField.norm_le_one_iff, hn]

theorem split_integer_identification (he : Isometry e) :
    ∃ E : ℤ_[p] ≃+* v.adicCompletionIntegers K,
      ∀ x : ℤ_[p], (E x : v.adicCompletion K) = e (x : ℚ_[p]) := by
  let h : ℤ_[p] →+* v.adicCompletionIntegers K := {
    toFun := fun x => ⟨e x, (split_integer_iff he x).mpr x.property⟩
    map_one' := Subtype.ext (map_one e)
    map_zero' := Subtype.ext (map_zero e)
    map_add' := fun x y => Subtype.ext (map_add e (x : ℚ_[p]) (y : ℚ_[p]))
    map_mul' := fun x y => Subtype.ext (map_mul e (x : ℚ_[p]) (y : ℚ_[p])) }
  have hi : Function.Injective h := fun _ _ H =>
    PadicInt.ext (e.injective (congrArg Subtype.val H))
  have hs : Function.Surjective h := by
    rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := e.surjective x
    exact ⟨⟨a,(split_integer_iff he a).mp hx⟩,rfl⟩
  exact ⟨RingEquiv.ofBijective h ⟨hi,hs⟩,fun _ => rfl⟩

end Manin
