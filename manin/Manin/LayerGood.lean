import Manin.LayerBCH
import Manin.CofiniteContraction

/-! Lemma 5.1. Build the local hypotheses at one good place using
the logarithm identities and an integral exponential line. -/

namespace Manin
open LieModule TensorProduct

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {V : Type*} {F N : V → Type*} [∀ v, Field (F v)] [∀ v, Algebra K (F v)]
    [∀ v, Group (N v)] {θ : ∀ v, F v → ℂ}
    {O : ∀ v, AddSubgroup (F v)} {U : ∀ v, Set (N v)}
    {lv : ∀ v, N v → F v ⊗[K] L} {n : ℕ} {ξ : L} {v : V}

theorem localLayer_of_bch (hξ : ξ ∈ lowerCentralSeries K L L n)
    {a : F v} (ha : a + a = 1) (hb : LayerBCH (lv v) a n)
    (hi : ∀ g, lv v g⁻¹ = -lv v g)
    (hc : ∀ x ∉ O v, ∃ t ∈ O v, θ v (t * x) ≠ 1)
    {h : F v → N v} (hh : ∀ t, lv v (h t) = t • ((1 : F v) ⊗ₜ[K] ξ))
    (hu : ∀ t ∈ O v, h t ∈ U v) :
    LocalLayer θ n lv O U (fun w => {z | lv w z ∈
      lowerCentralSeries (F w) (F w ⊗[K] L) (F w ⊗[K] L) (n + 1)}) ξ v := by
  let I := lowerCentralSeries (F v) (F v ⊗[K] L) (F v ⊗[K] L) (n + 1)
  have hsub := antitone_lowerCentralSeries (F v) (F v ⊗[K] L) (F v ⊗[K] L)
    (Nat.le_succ (n + 1))
  refine ⟨?_,hc,h,hu,?_⟩
  · intro z hz g
    have he := layer_conjugate hb ha hi g⁻¹ z hz
    rw [inv_inv] at he
    exact ⟨by simpa only [sub_add_cancel] using I.add_mem (hsub he) hz, he⟩
  · intro g t _
    have ht := (lowerCentralSeries (F v) (F v ⊗[K] L) (F v ⊗[K] L) n).smul_mem t
      (lowerCentralSeries_tmul (F v) 1 hξ)
    rw [← hh t] at ht
    have he := layer_commutator hb ha hi g (h t) ht
    refine ⟨?_, by rw [hh] at he; rw [← LieAlgebra.lie_smul t]; exact he⟩
    simpa only [sub_add_cancel] using I.add_mem (hsub he) (bracket_mem_next (lv v g) ht)

end Manin
