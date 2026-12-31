import Manin.RelativeVariation
import Mathlib.Data.Finset.Max

/-! Lemma 9.1. Select the largest remaining pole order and certify
noncancellation by one differential. No assumption about the order
of the sum is needed. -/

namespace Manin

variable {I T K M : Type*} [CommGroup T] [Field K] [AddCommGroup M] [Module K M]

theorem relative_maximum (s : Finset I) (m : I → ℕ)
    (χ : I → T →* K) (h : I → M) (hχ : Set.InjOn χ (↑s : Set I))
    (hp : ∃ i ∈ s, 0 < m i) (test : Set (M →ₗ[K] K))
    (hd : ∀ i ∈ s, 0 < m i → ∃ D ∈ test, D (h i) ≠ 0) :
    ∃ (d : ℕ) (D : M →ₗ[K] K), 0 < d ∧ (∀ i ∈ s, m i ≤ d) ∧ D ∈ test ∧
      let top := s.filter (fun i => m i = d)
      top.Nonempty ∧ relativeQ top χ h D ≠ 0 ∧
        (∀ b, relativeQ top χ h D b ≠ 0 →
          D (relativeLeading top χ h b) ≠ 0 ∧ relativeLeading top χ h b ≠ 0) ∧
        relativeLeading top χ h ≠ 0 := by
  obtain ⟨j,hj,hpos⟩ := hp
  obtain ⟨i,hi,hmax⟩ := s.exists_max_image m ⟨j,hj⟩
  have hm := hpos.trans_le (hmax j hj)
  obtain ⟨D,hD,hne⟩ := hd i hi hm
  let top := s.filter (fun k => m k = m i)
  have hit : i ∈ top := Finset.mem_filter.mpr ⟨hi,rfl⟩
  have hsub : (↑top : Set I) ⊆ ↑s := fun _ he => (Finset.mem_filter.mp he).1
  exact ⟨m i,D,hm,hmax,hD,⟨i,hit⟩,relative_variation (hχ.mono hsub) ⟨i,hit,hne⟩⟩

end Manin
