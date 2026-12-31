import Manin.UnitaryGlobal
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! A17. The normalized finite multiplicative Haar measure and the
disjoint decomposition of nonzero integral elements into unit cosets. -/

namespace Manin

open NumberField IsDedekindDomain MeasureTheory TopologicalSpace
open scoped Function

variable {K : Type} [Field K] [NumberField K]

noncomputable scoped instance unitaryFiniteBorel (v : HeightOneSpectrum (𝓞 K)) :
    MeasurableSpace (v.adicCompletion K)ˣ := borel _

theorem unitaryFiniteBorelSpace (v : HeightOneSpectrum (𝓞 K)) :
    BorelSpace (v.adicCompletion K)ˣ := ⟨rfl⟩

attribute [scoped instance] unitaryFiniteBorelSpace

def unitaryStratum (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) : Set (v.adicCompletion K)ˣ :=
  {x | Valued.v x.val = Multiplicative.ofAdd (-(n : ℤ))}

theorem unitaryStratum_zero (v : HeightOneSpectrum (𝓞 K)) :
    unitaryStratum v 0 = {x | Valued.v x.val = 1} := by
  simp [unitaryStratum]

theorem unitaryStratum_disjoint (v : HeightOneSpectrum (𝓞 K)) :
    Pairwise (Disjoint on unitaryStratum v) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  have h : (↑(Multiplicative.ofAdd (-(i : ℤ))) : WithZero (Multiplicative ℤ)) =
      Multiplicative.ofAdd (-(j : ℤ)) := Eq.trans (Eq.symm hi) hj
  have he : -(i : ℤ) = -(j : ℤ) := congrArg Multiplicative.toAdd (WithZero.coe_inj.mp h)
  omega

theorem unitaryStratum_union (v : HeightOneSpectrum (𝓞 K)) :
    (⋃ n, unitaryStratum v n) = {x | x.val ∈ v.adicCompletionIntegers K} := by
  ext x
  rw [Set.mem_iUnion]
  change (∃ n : ℕ, Valued.v x.val = Multiplicative.ofAdd (-(n : ℤ))) ↔ Valued.v x.val ≤ 1
  constructor
  · rintro ⟨n, hn⟩
    rw [hn, ← WithZero.coe_one, WithZero.coe_le_coe]
    change -(n : ℤ) ≤ 0
    omega
  · intro hx
    have hm : Valued.v x.val * Valued.v x.inv = 1 := by rw [← map_mul, x.val_inv, map_one]
    let a := WithZero.unzero (left_ne_zero_of_mul (hm.trans_ne one_ne_zero))
    have ha : (a : WithZero (Multiplicative ℤ)) = Valued.v x.val := WithZero.coe_unzero _
    rw [← ha, ← WithZero.coe_one, WithZero.coe_le_coe] at hx
    have ht : a.toAdd ≤ 0 := hx
    refine ⟨(-a.toAdd).toNat, ?_⟩
    rw [← ha, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    change a.toAdd = -(((-a.toAdd).toNat : ℕ) : ℤ)
    omega

theorem unitaryStratum_measurable (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    MeasurableSet (unitaryStratum v n) := by
  exact ((Valued.isOpen_sphere (v.adicCompletion K)
    (WithZero.coe_ne_zero (a := Multiplicative.ofAdd (-(n : ℤ))))).preimage
    Units.continuous_val).measurableSet

theorem unitary_uniformizer_exists (v : HeightOneSpectrum (𝓞 K)) :
    ∃ u : (v.adicCompletion K)ˣ, Valued.v u.val = Multiplicative.ofAdd (-1 : ℤ) := by
  obtain ⟨a, ha⟩ := v.valuation_exists_uniformizer K
  let b : v.adicCompletion K := a
  have hb : Valued.v b = Multiplicative.ofAdd (-1 : ℤ) :=
    (v.valuedAdicCompletion_eq_valuation' a).trans ha
  have hn : b ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hb
    exact (WithZero.coe_ne_zero).symm hb
  exact ⟨Units.mk0 b hn, hb⟩

theorem unitaryStratum_image (v : HeightOneSpectrum (𝓞 K)) {u : (v.adicCompletion K)ˣ}
    (hu : Valued.v u.val = Multiplicative.ofAdd (-1 : ℤ)) (n : ℕ) :
    unitaryStratum v n = (fun x => u ^ n * x) '' {x | Valued.v x.val = 1} := by
  have hp : Valued.v (u ^ n).val = Multiplicative.ofAdd (-(n : ℤ)) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hu, ← WithZero.coe_pow, ← ofAdd_nsmul,
      nsmul_eq_mul, mul_neg, mul_one]
  ext x
  constructor
  · intro hx
    refine ⟨(u ^ n)⁻¹ * x, ?_, mul_inv_cancel_left _ _⟩
    change Valued.v (((u ^ n)⁻¹ * x).val) = 1
    have he : Valued.v x.val = Valued.v (u ^ n).val := Eq.trans hx hp.symm
    rw [Units.val_mul, map_mul, he, ← map_mul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, map_one]
  · rintro ⟨y, hy, rfl⟩
    change Valued.v y.val = 1 at hy
    change Valued.v (u ^ n * y).val = _
    rw [Units.val_mul, map_mul, hp, hy, mul_one]

theorem unitary_finite_haar (v : HeightOneSpectrum (𝓞 K))
    (h : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :
    ∃ μ : Measure (v.adicCompletion K)ˣ, μ.IsHaarMeasure ∧ μ {x | Valued.v x.val = 1} = 1 := by
  let U : Set (v.adicCompletion K)ˣ := {x | Valued.v x.val = 1}
  have ho : IsOpen U :=
    (Valued.isOpen_sphere (v.adicCompletion K) one_ne_zero).preimage Units.continuous_val
  have hk : IsCompact U := by
    rw [Units.isEmbedding_val₀.isCompact_iff]
    have he : Units.val '' U = (v.adicCompletionIntegers K : Set (v.adicCompletion K)) \
        {x | Valued.v x < 1} := by
      ext x
      constructor
      · rintro ⟨u, hu, rfl⟩
        change Valued.v u.val = 1 at hu
        exact ⟨hu.le, not_lt_of_ge hu.ge⟩
      · rintro ⟨hx, hn⟩
        have he : Valued.v x = 1 := le_antisymm hx (le_of_not_gt hn)
        have hz : x ≠ 0 := by
          intro e
          rw [e, map_zero] at he
          exact zero_ne_one he
        exact ⟨Units.mk0 x hz, he, rfl⟩
    rw [he]
    exact h.diff (Valued.isOpen_ball _ _)
  let B : PositiveCompacts (v.adicCompletion K)ˣ := ⟨⟨U, hk⟩, by
    rw [ho.interior_eq]
    exact ⟨1, map_one _⟩⟩
  exact ⟨Measure.haarMeasure B, inferInstance, Measure.haarMeasure_self (K₀ := B)⟩

end Manin
