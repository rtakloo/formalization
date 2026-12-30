import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Proposition 6.1, steps 2–3. Iteration of local slice bounds. -/

namespace Manin
open scoped Classical

variable {ι E : Type*} {Y : ι → Type*}

/-- An ordered composition. The rightmost operator acts first. -/
noncomputable def sliceProduct (A : ∀ v, Y v → E → E) (L : List ι)
    (y : ∀ v, Y v) (Φ : E) : E :=
  L.foldr (fun v x => A v (y v) x) Φ

variable [SeminormedAddCommGroup E] {A : ∀ v, Y v → E → E}
    {Ω : ∀ v, Set (Y v)} {ρ : ℝ} {P : Finset ι → E → Prop}
    {L : List ι} {Φ : E}

/-- Admissibility records the central character and invariance at places
yet to act. Only places selected for the list require a local estimate. -/
theorem sliceProduct_le_prod (hρ : 0 ≤ ρ) (hΦ : P ∅ Φ) (hL : L.Nodup)
    (hstep : ∀ v ∈ L, ∀ S : Finset ι, v ∉ S → ∀ x, P S x → ∀ z : Y v,
      P (insert v S) (A v z x) ∧
      (z ∈ Ω v → ‖A v z x‖ ≤ ρ * ‖x‖) ∧ (z ∉ Ω v → ‖A v z x‖ ≤ ‖x‖))
    (y : ∀ v, Y v) :
    P L.toFinset (sliceProduct A L y Φ) ∧
    ‖sliceProduct A L y Φ‖ ≤ ‖Φ‖ * ∏ v ∈ L.toFinset, if y v ∈ Ω v then ρ else 1 := by
  induction L with
  | nil => simpa [sliceProduct] using hΦ
  | cons v L ih =>
    obtain ⟨hv, hL⟩ := List.nodup_cons.mp hL
    have hv' : v ∉ L.toFinset := by simpa using hv
    obtain ⟨hx, hbound⟩ := ih hL (fun w hw => hstep w (List.mem_cons_of_mem v hw))
    obtain ⟨hp, hin, hout⟩ := hstep v (List.mem_cons_self ..) L.toFinset hv' _ hx (y v)
    rw [List.toFinset_cons, Finset.prod_insert hv']
    refine ⟨hp, ?_⟩
    by_cases h : y v ∈ Ω v
    · rw [if_pos h, mul_left_comm]
      exact (hin h).trans (mul_le_mul_of_nonneg_left hbound hρ)
    · rw [if_neg h, one_mul]
      exact (hout h).trans hbound

/-- The norm loses one factor for each successful slice, and its square
is bounded by the corresponding product of one-place tests. -/
theorem sliceProduct_bounds (hρ : 0 ≤ ρ) (hΦ : P ∅ Φ) (hL : L.Nodup)
    (hstep : ∀ v ∈ L, ∀ S : Finset ι, v ∉ S → ∀ x, P S x → ∀ z : Y v,
      P (insert v S) (A v z x) ∧
      (z ∈ Ω v → ‖A v z x‖ ≤ ρ * ‖x‖) ∧ (z ∉ Ω v → ‖A v z x‖ ≤ ‖x‖))
    (y : ∀ v, Y v) :
    P L.toFinset (sliceProduct A L y Φ) ∧
    ‖sliceProduct A L y Φ‖ ≤ ‖Φ‖ * ρ ^ (L.toFinset.filter (fun v => y v ∈ Ω v)).card ∧
    ‖sliceProduct A L y Φ‖ ^ 2 ≤ ‖Φ‖ ^ 2 *
      ∏ v ∈ L.toFinset, if y v ∈ Ω v then ρ ^ 2 else 1 := by
  obtain ⟨hp, hb⟩ := sliceProduct_le_prod hρ hΦ hL hstep y
  rw [← Finset.prod_filter (fun v => y v ∈ Ω v) (fun _ => ρ), Finset.prod_const] at hb
  refine ⟨hp, hb, ?_⟩
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow, ← pow_mul, mul_comm _ (2 : ℕ), pow_mul] at hs
  rw [← Finset.prod_filter (fun v => y v ∈ Ω v) (fun _ => ρ ^ 2), Finset.prod_const]
  exact hs

end Manin
