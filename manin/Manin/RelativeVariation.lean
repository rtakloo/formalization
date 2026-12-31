import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Lemma 9.1, Step 3. The characters include the sign in the exponent.
The coefficient space can be the regular functions on the fiber, with
the tangent differential supplied as a linear functional. -/

namespace Manin

variable {I T K M : Type*} [CommGroup T] [Field K] [AddCommGroup M] [Module K M]

noncomputable def relativeLeading (s : Finset I) (χ : I → T →* K) (h : I → M) (b : T) : M :=
  ∑ i ∈ s, χ i b • h i

noncomputable def relativeQ (s : Finset I) (χ : I → T →* K) (h : I → M)
    (D : M →ₗ[K] K) (b : T) : K :=
  ∑ i ∈ s, χ i b * D (h i)

variable {s : Finset I} {χ : I → T →* K} {h : I → M} {D : M →ₗ[K] K}

theorem relativeQ_ne_zero (hχ : Set.InjOn χ (↑s : Set I)) (hd : ∃ i ∈ s, D (h i) ≠ 0) :
    relativeQ s χ h D ≠ 0 := by
  have hlin : LinearIndepOn K (fun i => (χ i : T → K)) (↑s : Set I) :=
    (linearIndependent_monoidHom T K).comp (fun i : (↑s : Set I) => χ i.val)
      (fun i j hij => Subtype.ext (hχ i.property j.property hij))
  obtain ⟨i, hi, hne⟩ := hd
  intro hz
  apply hne
  refine linearIndepOn_iff'.mp hlin s (fun j => D (h j)) (Set.Subset.refl _) ?_ i hi
  funext b
  have hb := congrFun hz b
  simp only [relativeQ, Pi.zero_apply] at hb
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  simpa only [mul_comm] using hb

theorem relative_differential (s : Finset I) (χ : I → T →* K) (h : I → M)
    (D : M →ₗ[K] K) (b : T) : D (relativeLeading s χ h b) = relativeQ s χ h D b := by
  simp only [relativeLeading, relativeQ, map_sum, map_smul, smul_eq_mul]

theorem relative_variation (hχ : Set.InjOn χ (↑s : Set I)) (hd : ∃ i ∈ s, D (h i) ≠ 0) :
    relativeQ s χ h D ≠ 0 ∧
    (∀ b, relativeQ s χ h D b ≠ 0 →
      D (relativeLeading s χ h b) ≠ 0 ∧ relativeLeading s χ h b ≠ 0) ∧
    relativeLeading s χ h ≠ 0 := by
  have hq := relativeQ_ne_zero hχ hd
  refine ⟨hq, ?_, ?_⟩
  · intro b hb
    have hn : D (relativeLeading s χ h b) ≠ 0 := by
      rw [relative_differential]
      exact hb
    exact ⟨hn, fun hz => hn (by rw [hz, map_zero])⟩
  · intro hz
    apply hq
    funext b
    simp only [← relative_differential, hz, Pi.zero_apply, map_zero]

/-- For a functional on functions, annihilation of constants turns
the differential test into actual variation on each indicated fiber. -/
theorem relative_fiber_variation {Z : Type*} {u : I → Z → K} {d : (Z → K) →ₗ[K] K}
    (h1 : d 1 = 0) {b : T} (hb : relativeQ s χ u d b ≠ 0) :
    ∃ z z' : Z, (∑ i ∈ s, χ i b * u i z) ≠ ∑ i ∈ s, χ i b * u i z' := by
  have hvar (c : K) : ∃ z : Z, relativeLeading s χ u b z ≠ c := by
    apply not_forall.mp
    intro hc
    have he : relativeLeading s χ u b = c • (1 : Z → K) := by
      funext z
      rw [hc z, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    apply hb
    rw [← relative_differential, he, map_smul, h1, smul_zero]
  obtain ⟨z, _⟩ := hvar 0
  obtain ⟨z', hz'⟩ := hvar (relativeLeading s χ u b z)
  exact ⟨z', z, by simpa only [relativeLeading, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] using hz'⟩

end Manin
