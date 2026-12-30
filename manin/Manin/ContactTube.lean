import Manin.LiftIntegral
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-! §6, Lemma 6.2. The geometric model supplies reduction r modulo the
square of the prime, its projection p to the residue point, and the
normal parameter w. Above a smooth point a the single residue e a is
exceptional, corresponding to contact of order greater than one. -/

namespace Manin

open MeasureTheory Set

variable {X Z A U : Type*}

noncomputable def contactTube (r : X → Z) (p : Z → A) (w : Z → U)
    (e : A → U) (T : Finset A) : Set X :=
  {x | p (r x) ∈ T ∧ w (r x) ≠ e (p (r x))}

noncomputable def contactTubeFiber (r : X → Z) (p : Z → A) (w : Z → U)
    (e : A → U) (a : A) : Set X :=
  {x | p (r x) = a ∧ w (r x) ≠ e a}

variable {r : X → Z} {p : Z → A} {w : Z → U} {e : A → U} {T : Finset A}
    {q : ℝ} {d : ℕ}

theorem isClopen_contactTube [TopologicalSpace X] (hr : IsLocallyConstant r) :
    IsClopen (contactTube r p w e T) := by
  let V := {z | p z ∈ T ∧ w z ≠ e (p z)}
  exact ⟨⟨hr Vᶜ⟩, hr V⟩

/-- Descent of stability from the action on the second reduction.
The two geometric inputs concern the smooth open and the exceptional residue. -/
theorem contactTube_stable {G : Type*} {R : G → X → X} {τ : G → Z → Z}
    (hr : ∀ g x, r (R g x) = τ g (r x))
    (hp : ∀ g z, p (τ g z) ∈ T ↔ p z ∈ T)
    (hw : ∀ g z, p z ∈ T → (w (τ g z) = e (p (τ g z)) ↔ w z = e (p z)))
    (g : G) (x : X) : R g x ∈ contactTube r p w e T ↔ x ∈ contactTube r p w e T := by
  change (p (r (R g x)) ∈ T ∧ w (r (R g x)) ≠ e (p (r (R g x)))) ↔ _
  rw [hr, hp]
  exact and_congr_right fun h => not_congr (hw g (r x) h)

/-- A normal parameter of absolute value q⁻¹ and the model metric give
the local logarithmic vector and the corresponding scalar height. -/
theorem contactTube_height {V : Type*} [AddCommGroup V] [Module ℝ V]
    {v : V} {u : X → V} {H t : X → ℝ} (κ : V →ₗ[ℝ] ℝ) (hq : 0 < q)
    (ht : ∀ x, p (r x) ∈ T → w (r x) ≠ e (p (r x)) → t x = q⁻¹)
    (hu : ∀ x, p (r x) ∈ T → t x ≠ 0 → u x = Real.log (t x)⁻¹ • v)
    (hH : ∀ x, H x = Real.exp (κ (u x))) {x : X} (hx : x ∈ contactTube r p w e T) :
    u x = Real.log q • v ∧ H x = q ^ (κ v) := by
  have he := ht x hx.1 hx.2
  have hne : t x ≠ 0 := he.trans_ne (inv_ne_zero hq.ne')
  have hv := hu x hx.1 hne
  rw [he, inv_inv] at hv
  exact ⟨hv, by rw [hH, hv, map_smul, smul_eq_mul, Real.rpow_def_of_pos hq]⟩

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]

/-- Each point has a unique reduction, so the fibers form a disjoint union. -/
theorem measureReal_contactTube (hr : IsLocallyConstant r)
    (hm : ∀ a ∈ T, μ.real (contactTubeFiber r p w e a) = (q - 1) / q ^ (d + 1)) :
    μ.real (contactTube r p w e T) = (T.card : ℝ) * (q - 1) / q ^ (d + 1) := by
  have hU : contactTube r p w e T = ⋃ a ∈ T, contactTubeFiber r p w e a := by
    ext x
    simp only [contactTube, contactTubeFiber, mem_setOf_eq, mem_iUnion]
    constructor
    · exact fun h => ⟨_,h.1,rfl,h.2⟩
    · rintro ⟨a,ha,he,h⟩
      exact ⟨he.symm ▸ ha, by rwa [he]⟩
  have hd : Set.PairwiseDisjoint (↑T) (contactTubeFiber r p w e) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.1.symm.trans hb.1)
  have hf (a : A) (_ : a ∈ T) : MeasurableSet (contactTubeFiber r p w e a) :=
    (hr {z | p z = a ∧ w z ≠ e a}).measurableSet
  rw [hU, measureReal_biUnion_finset hd hf, Finset.sum_congr rfl hm,
    Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

/-- Derive the fiber formula from the q equal normal parts of a full
residue fiber of mass q raised to minus the dimension. -/
theorem measureReal_contactTube_of_equal_parts [Fintype U] (hr : IsLocallyConstant r)
    (hq : (Fintype.card U : ℝ) = q) (hq₀ : 0 < q)
    (hm : ∀ a ∈ T, μ.real {x | p (r x) = a} = 1 / q ^ d)
    (he : ∀ a ∈ T, ∀ i, μ.real {x | p (r x) = a ∧ w (r x) = i} =
      μ.real {x | p (r x) = a ∧ w (r x) = e a}) :
    μ.real (contactTube r p w e T) = (T.card : ℝ) * (q - 1) / q ^ (d + 1) := by
  refine measureReal_contactTube hr fun a ha => ?_
  let D := {x | p (r x) = a}
  let P := fun i => {x | p (r x) = a ∧ w (r x) = i}
  have hD : D = ⋃ i, P i := by ext x; simp [D,P]
  have hd : Pairwise (fun i j => Disjoint (P i) (P j)) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (hi.2.symm.trans hj.2)
  have hp (i) : MeasurableSet (P i) := (hr {z | p z = a ∧ w z = i}).measurableSet
  have hE : contactTubeFiber r p w e a = D \ P (e a) := by
    ext x
    exact ⟨fun h => ⟨h.1,fun k => h.2 k.2⟩,fun h => ⟨h.1,fun k => h.2 ⟨h.1,k⟩⟩⟩
  rw [hE, (measureReal_lift_parts (e a) hq hD hd hp (measure_ne_top _ _) (he a ha)).2,
    show μ.real D = _ from hm a ha, pow_succ q d]
  field_simp

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
/-- Normalize the actual finite measure, keeping the mass of the whole
compactification in the denominator. -/
theorem relative_mass_contactTube (hne : μ Set.univ ≠ 0)
    (hm : μ.real (contactTube r p w e T) = (T.card : ℝ) * (q - 1) / q ^ (d + 1)) :
    IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) ∧
      ((μ Set.univ)⁻¹ • μ).real (contactTube r p w e T) =
        (T.card : ℝ) * (q - 1) / (q ^ (d + 1) * μ.real Set.univ) := by
  refine ⟨⟨by rw [Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hne (measure_ne_top _ _)]⟩, ?_⟩
  rw [measureReal_ennreal_smul_apply, ENNReal.toReal_inv, hm, mul_comm,
    ← div_eq_mul_inv, div_div, measureReal_def]

end Manin
