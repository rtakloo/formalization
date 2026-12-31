import Manin.ContactRate
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! §6.1 and Corollary 6.4. A divergent family of split rational primes
supplies nonsummable event masses, using only one component at each good place. -/

namespace Manin

open Filter Asymptotics MeasureTheory

variable {ι : Type*} {P : Set ι} {q : ι → ℝ}

/-- Select a place of the indicated norm over each split rational prime apart from
finitely many exceptions. Distinct residue cardinalities force injectivity. -/
theorem split_norm_reciprocals_not_summable {Q : Set ℕ}
    (hdiv : ¬ Summable (fun p : Q => (p.val : ℝ)⁻¹))
    (hplace : ∀ᶠ p : Q in cofinite, ∃ v : P, q v = (p.val : ℝ)) :
    ¬ Summable (fun v : P => (q v)⁻¹) := by
  classical
  intro hs
  let T : Set Q := {p | ∃ v : P, q v = (p.val : ℝ)}
  choose e he using fun p : T => (show ∃ v : P, q v = (p.val.val : ℝ) from p.property)
  have hi : Function.Injective e := by
    intro p p' h
    apply Subtype.ext
    apply Subtype.ext
    exact Nat.cast_injective (R := ℝ) ((he p).symm.trans ((congrArg (fun v : P => q v) h).trans (he p')))
  let f := fun p : Q => (p.val : ℝ)⁻¹
  have ht : Summable (f ∘ (↑) : T → ℝ) := by
    refine (hs.comp_injective hi).congr (fun p => ?_)
    exact congrArg Inv.inv (he p)
  apply hdiv
  have heq : T.indicator f =ᶠ[cofinite] f := by
    filter_upwards [hplace] with p hp
    exact Set.indicator_of_mem (show p ∈ T from hp) f
  exact (summable_congr_cofinite heq).mp (summable_subtype_iff_indicator.mp ht)

variable {Y : ι → Type*} [∀ v, MeasurableSpace (Y v)]
    (m : ∀ v, Measure (Y v)) (Ω : ∀ v, Set (Y v))

/-- A cofinite lower bound on the split places suffices. No restriction is placed on
the events at other places. -/
theorem slice_divergence_of_split_lower
    (hdiv : ¬ Summable (fun v : P => (q v)⁻¹))
    (hq : Tendsto (fun v : P => q v) cofinite atTop)
    (hl : ∀ᶠ v : P in cofinite, 1 / (2 * q v) ≤ (m v).real (Ω v)) :
    ¬ Summable (fun v => (m v).real (Ω v)) := by
  intro hs
  apply hdiv
  refine Summable.of_norm_bounded_eventually (fun v : P => 2 * (m v).real (Ω v))
    ((hs.subtype P).mul_left 2) ?_
  filter_upwards [hl, hq.eventually_ge_atTop 1] with v hv hp
  have hpos : 0 ≤ q v := zero_le_one.trans hp
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos)]
  rw [one_div, mul_inv] at hv
  linarith

/-- Use the split-component mass formula, total mass estimate and point estimate
to obtain the divergence hypothesis of PhaseSlices. -/
theorem slice_divergence_of_split_contact [∀ v, IsFiniteMeasure (m v)]
    {N ω : ι → ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hdiv : ¬ Summable (fun v : P => (q v)⁻¹))
    (hq : Tendsto (fun v : P => q v) cofinite atTop)
    (hω : (fun v : P => ω v - 1) =O[cofinite] (fun v : P => (q v)⁻¹))
    (hN : (fun v : P => N v - q v ^ (d - 1)) =O[cofinite]
      (fun v : P => q v ^ (d - 1) * Real.sqrt (q v)⁻¹))
    (hpart : ∀ᶠ v : P in cofinite, ∃ S ⊆ Ω v, (m v).real S =
      N v * (q v - 1) / (q v ^ (d + 1) * ω v)) :
    ¬ Summable (fun v => (m v).real (Ω v)) := by
  refine slice_divergence_of_split_lower m Ω hdiv hq ?_
  have hl := (split_contact_rate (ω := fun v : P => ω v) (N := fun v : P => N v)
    hd hq hω hN).2
  filter_upwards [hpart, hl] with v hv h
  obtain ⟨S, hS, hm⟩ := hv
  exact h.trans (hm.symm.le.trans (measureReal_mono hS))

end Manin
