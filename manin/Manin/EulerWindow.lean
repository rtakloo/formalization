import Manin.GeometricExpansion
import Manin.WindowStable

/-! §3. Identifying the finite products of inverse operators with the ideal sum
simultaneously on a lower set. -/

namespace Manin

open Filter
open scoped BoundedContinuousFunction

/-- Exponents at the first n places index a family of ideals that eventually
includes each ideal. Logarithmic shifts add and twisted weights multiply. -/
def EulerIndexing {α W : Type*} [NormedAddCommGroup W] (L : α → W)
    (weight : α → ℂ) (m : ℕ → ℕ) (w : ℕ → ℕ → W) (z : ℕ → ℕ → ℂ) : Prop :=
  ∃ P : ℕ → α → Prop, (∀ i, ∀ᶠ n in atTop, P n i) ∧
    ∀ n, ∃ e : (∀ v : Fin n, Fin (m v) → ℕ) ≃ {i // P n i}, ∀ k,
      L (e k) = (∑ v : Fin n, ∑ i : Fin (m v), k v i • w v i) ∧
      weight (e k) = (∏ v : Fin n, ∏ i : Fin (m v), z v i ^ k v i)

/-- Evaluate the product expansion at one bounded continuous test and center. -/
theorem hasSum_regularInverse_apply {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W]
    [BorelSpace W] (w : ℕ → ℕ → W) {z : ℕ → ℕ → ℂ} {m : ℕ → ℕ}
    (hz : ∀ v, ∀ i < m v, ‖z v i‖ < 1) (n : ℕ) (F : W →ᵇ ℂ) (s : W) :
    HasSum (fun k : ∀ v : Fin n, Fin (m v) → ℕ =>
      (∏ v : Fin n, ∏ i : Fin (m v), z v i ^ k v i) *
      F (s - ∑ v : Fin n, ∑ i : Fin (m v), k v i • w v i))
      (regularProduct (fun v => localInverse (w v) (z v) (m v)) n F s) := by
  let E : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ)) →+ ℂ :=
    { toFun := fun A => A F s
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hc : Continuous E :=
    BoundedContinuousFunction.continuous_eval_const.comp
      (show Continuous (fun A : (W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ) => A F) from
        continuous_id.clm_apply continuous_const)
  have h := (regularProduct_localInverse_expansion w hz n).2.map E hc
  change HasSum (fun k : ∀ v : Fin n, Fin (m v) → ℕ =>
      atomShift (∑ v : Fin n, ∑ i : Fin (m v), k v i • w v i)
        (∏ v : Fin n, ∏ i : Fin (m v), z v i ^ k v i) F s)
      (regularProduct (fun v => localInverse (w v) (z v) (m v)) n F s) at h
  simpa only [atomShift_apply] using h

/-- On each lower set the inverses eventually give the full ideal sum.
The indexing subsets need only include each ideal eventually. -/
theorem eventually_inverse_eq_ideal {α I : Type*} [Fintype I]
    {L : α → I → ℝ} {weight : α → ℂ} {m : ℕ → ℕ} {w : ℕ → ℕ → I → ℝ}
    {z : ℕ → ℕ → ℂ} (he : EulerIndexing L weight m w z)
    (hz : ∀ v, ∀ i < m v, ‖z v i‖ < 1) (hf : ∀ b, {i | L i ≤ b}.Finite)
    {ψ : (I → ℝ) → ℂ} (hk : HasCompactSupport ψ) {F : (I → ℝ) →ᵇ ℂ}
    (hF : ∀ t, F t = ψ (-t)) (t : I → ℝ) :
    ∀ᶠ n in atTop, ∀ s ≤ t,
      regularProduct (fun v => localInverse (w v) (z v) (m v)) n F s =
        ∑' i, weight i * ψ (L i - s) := by
  classical
  obtain ⟨P, hp, hindex⟩ := he
  filter_upwards [eventually_ideal_sum_stable hf hp hk weight t] with n hn s hs
  obtain ⟨e, he⟩ := hindex n
  have h : HasSum (fun i : {i // P n i} => weight i * ψ (L i - s))
      (regularProduct (fun v => localInverse (w v) (z v) (m v)) n F s) := by
    apply e.hasSum_iff.mp
    simpa only [Function.comp_def, fun k => (he k).1, fun k => (he k).2, hF, neg_sub] using
      hasSum_regularInverse_apply w hz n F s
  rw [← h.tsum_eq, ← hn s hs]
  simpa only [Set.indicator, Set.mem_setOf_eq] using
    (tsum_subtype {i | P n i} (fun i => weight i * ψ (L i - s)))

end Manin
