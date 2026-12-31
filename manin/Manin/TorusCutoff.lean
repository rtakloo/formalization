import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! Proposition 8.4. Multiply tests on a compact cylinder by a fixed
cutoff in the logarithmic variable, then extend by zero. -/

namespace Manin
open Set
open scoped Classical

variable {C L : Type*} [TopologicalSpace C] [TopologicalSpace L]

theorem exists_torus_cutoff [LocallyCompactSpace L] [T2Space L] {Φ : C × L → ℂ}
    (hΦc : HasCompactSupport Φ) :
    ∃ b : L → ℝ, Continuous b ∧ HasCompactSupport b ∧ (∀ y, b y ∈ Icc (0 : ℝ) 1) ∧
      ∀ z ∈ tsupport Φ, b z.2 = 1 := by
  have hk : IsCompact (Prod.snd '' tsupport Φ) :=
    (show IsCompact (tsupport Φ) from hΦc).image continuous_snd
  obtain ⟨b,hb,_,hc,hr⟩ := exists_continuous_one_zero_of_isCompact hk isClosed_empty
    (disjoint_empty _)
  exact ⟨b,b.continuous,hc,hr,fun z hz => hb ⟨z,hz,rfl⟩⟩

variable (b : L → ℝ) (f : C(C × ↥(tsupport b), ℂ))

noncomputable def torusCutoff (z : C × L) : ℂ :=
  if h : z.2 ∈ tsupport b then f (z.1,⟨z.2,h⟩) * (b z.2 : ℂ) else 0

theorem torusCutoff_continuous (hb : Continuous b) : Continuous (torusCutoff b f) := by
  let S : Set (C × L) := {z | z.2 ∈ tsupport b}
  let T : Set (C × L) := {z | b z.2 = 0}
  have hs : IsClosed S := (isClosed_tsupport b).preimage continuous_snd
  have ht : IsClosed T := isClosed_eq (hb.comp continuous_snd) continuous_const
  have hU : S ∪ T = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : b z.2 = 0
    · exact Or.inr hz
    · exact Or.inl (subset_closure (show z.2 ∈ Function.support b from hz))
  rw [continuous_iff_continuousOn_univ, ← hU]
  refine ContinuousOn.union_isClosed hs ht ?_ ?_
  · apply continuousOn_iff_continuous_restrict.mpr
    let r : S → C × ↥(tsupport b) := fun z => (z.val.1,⟨z.val.2,z.property⟩)
    have hr : Continuous r := continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.snd.subtype_mk fun z : S => z.property)
    have he : S.restrict (torusCutoff b f) = fun z => f (r z) * (b z.val.2 : ℂ) := by
      funext z
      exact dif_pos (show z.val.2 ∈ tsupport b from z.property)
    rw [he]
    exact (f.continuous.comp hr).mul
      (Complex.continuous_ofReal.comp (hb.comp continuous_subtype_val.snd))
  · refine (continuousOn_const (c := (0 : ℂ))).congr ?_
    intro z hz
    change b z.2 = 0 at hz
    by_cases h : z.2 ∈ tsupport b <;> simp [torusCutoff, h, hz]

theorem torusCutoff_measurable [MeasurableSpace (C × L)] [OpensMeasurableSpace (C × L)]
    (hb : Continuous b) : Measurable (torusCutoff b f) :=
  (torusCutoff_continuous b f hb).measurable

theorem torusCutoff_compact [CompactSpace C] (hb : HasCompactSupport b) :
    HasCompactSupport (torusCutoff b f) := by
  refine HasCompactSupport.intro'
    ((isCompact_univ (X := C)).prod (show IsCompact (tsupport b) from hb))
    (isClosed_univ.prod (isClosed_tsupport b)) (fun z hz => ?_)
  have h : z.2 ∉ tsupport b := fun h => hz ⟨mem_univ _, h⟩
  exact dif_neg h

theorem torusCutoff_norm_le [CompactSpace C] [CompactSpace ↥(tsupport b)] (z : C × L) :
    ‖torusCutoff b f z‖ ≤ ‖f‖ * ‖b z.2‖ := by
  by_cases h : z.2 ∈ tsupport b
  · rw [torusCutoff, dif_pos h, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)
  · rw [torusCutoff, dif_neg h, norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem torusCutoff_add (g : C(C × ↥(tsupport b), ℂ)) (z : C × L) :
    torusCutoff b (f + g) z = torusCutoff b f z + torusCutoff b g z := by
  by_cases h : z.2 ∈ tsupport b <;> simp [torusCutoff,h,add_mul]

theorem torusCutoff_smul (a : ℂ) (z : C × L) :
    torusCutoff b (a • f) z = a • torusCutoff b f z := by
  by_cases h : z.2 ∈ tsupport b <;> simp [torusCutoff,h,smul_eq_mul,mul_assoc]

theorem torusCutoff_product {χ : C → ℂ} {g : L → ℂ}
    (hf : ∀ z, f z = χ z.1 * g z.2.val) (z : C × L) :
    torusCutoff b f z = χ z.1 * (g z.2 * (b z.2 : ℂ)) := by
  by_cases h : z.2 ∈ tsupport b
  · rw [torusCutoff, dif_pos h, hf, mul_assoc]
  · have hz : b z.2 = 0 := by
      by_contra hn
      exact h (subset_closure hn)
    simp [torusCutoff,h,hz]

theorem torusCutoff_recover {Φ : C × L → ℂ}
    (hb : ∀ z ∈ tsupport Φ, b z.2 = 1)
    (hf : ∀ z, f z = Φ (z.1,z.2.val)) (z : C × L) :
    torusCutoff b f z = Φ z := by
  by_cases hz : Φ z = 0
  · by_cases h : z.2 ∈ tsupport b <;> simp [torusCutoff,h,hf,hz]
  · have he : b z.2 = 1 := hb z (subset_closure hz)
    have h : z.2 ∈ tsupport b := subset_closure (show b z.2 ≠ 0 from he.trans_ne one_ne_zero)
    simp [torusCutoff,h,hf,he]

noncomputable def torusCutoffRestrict {Φ : C × L → ℂ} (hΦ : Continuous Φ) :
    C(C × ↥(tsupport b), ℂ) :=
  ⟨fun z => Φ (z.1,z.2.val),
    hΦ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩

theorem torusCutoff_restrict {Φ : C × L → ℂ} (hΦ : Continuous Φ)
    (hb : ∀ z ∈ tsupport Φ, b z.2 = 1) :
    torusCutoff b (torusCutoffRestrict b hΦ) = Φ :=
  funext (torusCutoff_recover b (torusCutoffRestrict b hΦ) hb (fun _ => rfl))

end Manin
