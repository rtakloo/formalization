import Manin.UnitaryDivWeights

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

noncomputable def unitaryRatio (D : UnitaryTuple q) (c e : UnitaryLabels q)
    (X : ι → ℝ) : ℝ :=
  unitaryPopulation q I (unitaryFree q) e (unitaryDivScale q D X) /
    unitaryPopulation q I (unitaryFree q) c X / (∏ i, (idealNorm (D i))⁻¹)

include h hp hi hs in
theorem unitary_ratio {α : Type} {l : Filter α} (D : α → UnitaryTuple q)
    (c e : α → UnitaryLabels q) (X : α → ι → ℝ)
    (hx : Tendsto (fun x => unitaryDivScale q (D x) (X x)) l atTop) :
    Tendsto (fun x => unitaryRatio q I (D x) (c x) (e x) (X x)) l (𝓝 1) := by
  have ht := unitary_original_top q D X hx
  have hu := unitary_vary_classes q I (unitary_scalar q I h hi hs) c ht
  have hn := unitary_vary_classes q I (unitary_scalar q I h hi hs) e hx
  have ha := unitary_scalar_pos q I hp hi S
  have hm := hn.div hu ha.ne'
  rw [div_self ha.ne'] at hm
  refine hm.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (fun _ : ι => (1:ℝ)))] with x hy
  have hvol := unitary_volume_pos (X := X x) fun i => zero_lt_one.trans_le (hy i)
  dsimp only [Pi.div_apply,unitaryRatio]
  rw [unitary_div_volume,unitaryTupleNorm,Nat.cast_prod,Finset.prod_inv_distrib]
  simp only [idealNorm,div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

include h hp hi hs in
theorem unitary_ratio_prior {α : Type} {l : Filter α} (A D : α → UnitaryTuple q)
    (c : α → UnitaryLabels q) (X : α → ι → ℝ)
    (hx : Tendsto (fun x => unitaryDivScale q (D x) (unitaryDivScale q (A x) (X x))) l atTop) :
    Tendsto (fun x => unitaryRatio q I (D x) (unitaryDivClass q (A x) (c x))
      (unitaryDivClass q (D x) (unitaryDivClass q (A x) (c x)))
      (unitaryDivScale q (A x) (X x))) l (𝓝 1) :=
  unitary_ratio q I h hp hi hs D _ _ _ hx

include h hp hi hs in
theorem unitary_ratio_bound {α : Type} {l : Filter α} (D : α → UnitaryTuple q)
    (c e : α → UnitaryLabels q) (X : α → ι → ℝ)
    (hx : Tendsto (fun x => unitaryDivScale q (D x) (X x)) l atTop) :
    ∀ᶠ x in l, 0 < unitaryPopulation q I (unitaryFree q) (c x) (X x) ∧
      0 < unitaryPopulation q I (unitaryFree q) (e x) (unitaryDivScale q (D x) (X x)) ∧
      unitaryPopulation q I (unitaryFree q) (e x) (unitaryDivScale q (D x) (X x)) /
        unitaryPopulation q I (unitaryFree q) (c x) (X x) ≤ 2 * ∏ i, (idealNorm (D x i))⁻¹ := by
  have he : ∀ᶠ Y in atTop, ∀ d, 0 < unitaryPopulation q I (unitaryFree q) d Y := by
    filter_upwards [unitary_scalar_lower q I h hp hi hs,
      eventually_ge_atTop (fun _ : ι => (1:ℝ))] with Y hy hY
    exact fun d => (mul_pos (half_pos (unitary_scalar_pos q I hp hi S))
      (unitary_volume_pos (X := Y) fun i => zero_lt_one.trans_le (hY i))).trans (hy d)
  filter_upwards [(unitary_original_top q D X hx).eventually he,hx.eventually he,
    (unitary_ratio q I h hp hi hs D c e X hx).eventually (gt_mem_nhds one_lt_two)] with x ho hf hr
  exact ⟨ho _,hf _,(div_le_iff₀ (Finset.prod_pos fun i _ =>
    inv_pos.mpr (zero_lt_one.trans_le (one_le_idealNorm (D x i))))).mp (le_of_lt hr)⟩

end Manin
