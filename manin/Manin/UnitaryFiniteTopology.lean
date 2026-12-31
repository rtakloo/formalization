import Manin.UnitaryFinite

/-! The finite idèle norm is constant on the translates of the open
subgroup where both finite components are integral. -/

namespace Manin

open NumberField IsDedekindDomain Filter Topology
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

private theorem finite_norm_integral (x : NarrowIdele K)
    (hf : ∀ v : HeightOneSpectrum (𝓞 K), x.val.2 v ∈ v.adicCompletionIntegers K)
    (hi : ∀ v : HeightOneSpectrum (𝓞 K), x.inv.2 v ∈ v.adicCompletionIntegers K) :
    unitaryFiniteNorm x = 1 := by
  unfold unitaryFiniteNorm
  apply finprod_eq_one_of_forall_eq_one
  intro v
  have hmul : x.val.2 v * x.inv.2 v = 1 :=
    congrArg (fun a : AdeleRing (𝓞 K) K => a.2 v) x.val_inv
  have hv : Valued.v (x.val.2 v) = 1 := by
    refine le_antisymm (hf v) ?_
    have hinv : Valued.v (x.inv.2 v) ≤ 1 := hi v
    calc
      1 = Valued.v (x.val.2 v) * Valued.v (x.inv.2 v) := by rw [← map_mul, hmul, map_one]
      _ ≤ Valued.v (x.val.2 v) * 1 := mul_le_mul_left' hinv _
      _ = Valued.v (x.val.2 v) := mul_one _
  have hn := hv.trans_ne one_ne_zero
  have hu : WithZero.unzero hn = 1 := WithZero.coe_inj.mp ((WithZero.coe_unzero hn).trans hv)
  change (Ideal.absNorm v.asIdeal : ℝ) ^ (WithZero.unzero hn).toAdd = 1
  rw [hu, toAdd_one, zpow_zero]

private theorem finite_norm_near_one (K : Type) [Field K] [NumberField K] :
    ∀ᶠ x : NarrowIdele K in 𝓝 1, unitaryFiniteNorm x = 1 := by
  let U : Set (FiniteAdeleRing (𝓞 K) K) := {a | ∀ v, a v ∈ v.adicCompletionIntegers K}
  have ho : IsOpen U :=
    RestrictedProduct.isOpen_forall_mem
      (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletionIntegers K)
      (fun _ => Valued.valuationSubring_isOpen _)
  have h : (1 : FiniteAdeleRing (𝓞 K) K) ∈ U := fun v => one_mem _
  have hf : Continuous (fun x : NarrowIdele K => x.val.2) := Units.continuous_val.snd
  have hi : Continuous (fun x : NarrowIdele K => x.inv.2) := Units.continuous_coe_inv.snd
  filter_upwards [(ho.preimage hf).mem_nhds (x := 1) h,
    (ho.preimage hi).mem_nhds (x := 1) h] with x hx hy
  exact finite_norm_integral x hx hy

/-- Continuity for the idèle topology, by translating integral units. -/
theorem unitaryFiniteNorm_continuous (K : Type) [Field K] [NumberField K] :
    Continuous (unitaryFiniteNorm (K := K)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have ht : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (continuous_const.mul continuous_id :
      Continuous (fun y => x⁻¹ * y)).tendsto x
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (finite_norm_near_one K)] with y hy
  calc
    unitaryFiniteNorm x = unitaryFiniteNorm x * unitaryFiniteNorm (x⁻¹ * y) := by rw [hy, mul_one]
    _ = unitaryFiniteNorm y := by rw [← unitaryFiniteNorm_mul, mul_inv_cancel_left]

end Manin
