import Manin.UnitarySieveStep
import Manin.UnitarySquareTail
import Manin.UnitaryEulerDensity
import Manin.NarrowFinite

namespace Manin
open Filter Topology IsDedekindDomain NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
variable (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)

variable {a b : ι → ℝ} {S : Finset ℕ}
variable (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))
    (hs : ∀ i, UnitaryRaySupport (q i) S)

noncomputable def unitaryScalar (a b : ι → ℝ) (S : Finset ℕ) : ℝ :=
  unitaryBoxMain q a b * ∏' p : UnitaryOutside S, unitarySieveFactor K p.val

include hp hi in
theorem unitary_scalar_pos (S : Finset ℕ) : 0 < unitaryScalar q a b S := by
  obtain ⟨W, hw, he⟩ := unitary_sieve_product K S
  unfold unitaryScalar
  rw [he.tprod_eq]
  exact mul_pos (unitary_box_main_pos q I hp hi) hw

include h hi hs in
theorem unitary_scalar :
    UnitaryLimit q I (unitaryFree q) (unitaryScalar q a b S) := by
  intro c
  obtain ⟨C,hc,hb⟩ := unitary_boxes_bound q I h
  obtain ⟨W,_,hw⟩ := unitary_sieve_product K S
  unfold unitaryScalar
  rw [hw.tprod_eq]
  let d := ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ)
  have hu := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).comp_injective
    (Subtype.val_injective (p := fun p : ℕ => p.Prime ∧ p ∉ S))
  refine unitary_sieve_limit
    (g := fun T X => unitaryPopulation q I (unitaryGood q (T.image Subtype.val)) c X /
      unitaryVolume X) (h := fun p : UnitaryOutside S => d * (d+1) * C * ((p.val : ℝ)^2)⁻¹)
    (fun p => by dsimp [d]; positivity) (hu.mul_left _) hw ?_ ?_
  · intro T
    have ht : ∀ p ∈ T.image Subtype.val, Nat.Prime p ∧ p ∉ S := by
      intro p hmem
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hmem
      exact v.property
    have hl := unitary_finite_sieve q I h hi hs ht c
    rw [Finset.prod_image Subtype.val_injective.injOn] at hl
    exact hl
  · filter_upwards [eventually_ge_atTop (fun _ : ι => (1:ℝ))] with X hx
    exact unitary_square_tail q I hs hc hb c X (fun i => zero_lt_one.trans_le (hx i))

theorem unitary_vary_classes {e : UnitaryTuple q → Prop} {A : ℝ} (he : UnitaryLimit q I e A)
    {α : Type} {l : Filter α} (c : α → UnitaryLabels q) {X : α → ι → ℝ}
    (hx : Tendsto X l atTop) :
    Tendsto (fun x => unitaryPopulation q I e (c x) (X x) / unitaryVolume (X x)) l (𝓝 A) := by
  intro U hu
  have hall : ∀ᶠ x in l, ∀ d : UnitaryLabels q,
      unitaryPopulation q I e d (X x) / unitaryVolume (X x) ∈ U :=
    Filter.eventually_all.mpr fun d => ((he d).comp hx).eventually hu
  exact hall.mono fun x h' => h' (c x)

noncomputable def unitaryWeight (e : UnitaryTuple q → Prop) (c : UnitaryLabels q)
    (X : ι → ℝ) : ℝ :=
  unitaryPopulation q I (fun J => e J ∧ unitaryFree q J) c X /
    unitaryPopulation q I (unitaryFree q) c X

include h hp hi hs in
theorem unitary_scalar_lower :
    ∀ᶠ X in atTop, ∀ c : UnitaryLabels q,
      unitaryScalar q a b S / 2 * unitaryVolume X < unitaryPopulation q I (unitaryFree q) c X := by
  refine Filter.eventually_all.mpr fun c => ?_
  have ht := (unitary_scalar q I h hi hs c).eventually
    (lt_mem_nhds (half_lt_self (unitary_scalar_pos q I hp hi S)))
  filter_upwards [ht,eventually_ge_atTop (fun _ : ι => (1:ℝ))] with X hx hy
  exact (lt_div_iff₀ (unitary_volume_pos fun i => zero_lt_one.trans_le (hy i))).mp hx

include h hp hi hs in
theorem unitary_weight_one :
    ∀ᶠ X in atTop, ∀ c : UnitaryLabels q, unitaryWeight q I (fun _ => True) c X = 1 := by
  filter_upwards [unitary_scalar_lower q I h hp hi hs,
    eventually_ge_atTop (fun _ : ι => (1:ℝ))] with X hx hy
  intro c
  have hv := unitary_volume_pos (X := X) fun i => zero_lt_one.trans_le (hy i)
  have hp' := (mul_pos (half_pos (unitary_scalar_pos q I hp hi S)) hv).trans (hx c)
  simpa only [unitaryWeight,true_and] using div_self hp'.ne'

end Manin
