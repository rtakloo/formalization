import Manin.UnitaryScalar
import Manin.UnitaryLogBound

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

def unitaryResidual (P : Finset ℕ) (J : UnitaryTuple q) : Prop :=
  unitaryFree q J ∧ ∀ p ∈ P, ¬ p ∣ unitaryTupleNorm q J

include hs in
theorem unitary_residual_bound {C : ℝ} (hb : UnitaryLinear q I C) (hc : 0 < C)
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (c : UnitaryLabels q)
    (X : ι → ℝ) (hx : ∀ i, 0 < X i) :
    unitaryPopulation q I (unitaryFree q) c X / unitaryVolume X -
      unitaryPopulation q I (unitaryResidual q P) c X / unitaryVolume X ≤
        ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ) * C * ∑ p ∈ P, (p:ℝ)⁻¹ := by
  let E := fun J : UnitaryTuple q => ∃ p ∈ P, p ∣ unitaryTupleNorm q J
  have hf : ∀ J, unitaryFree q J → unitaryResidual q P J ∨ E J := by
    intro J hJ
    by_cases he : E J
    · exact Or.inr he
    exact Or.inl ⟨hJ,fun p hp' hd => he ⟨p,hp',hd⟩⟩
  have he := (unitary_population_mono q I hf c X).trans
    (unitary_population_or q I (unitaryResidual q P) E c X)
  have hu := unitary_population_cover q I P E (fun p J => p ∣ unitaryTupleNorm q J)
    (fun _ he => he) c X
  rw [← sub_div, div_le_iff₀ (unitary_volume_pos hx), sub_le_iff_le_add,add_comm]
  refine he.trans (add_le_add le_rfl (hu.trans ?_))
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp' => (unitary_prime_bound q I hs (hP p hp') hb hc c X hx).trans_eq ?_
  rw [div_eq_mul_inv,mul_right_comm]

include h hi hs in
theorem unitary_residual_limit {α : Type} {l : Filter α} (P : α → Finset ℕ)
    (hP : ∀ x, ∀ p ∈ P x, Nat.Prime p) (c : α → UnitaryLabels q)
    {X : α → ι → ℝ} (hx : Tendsto X l atTop)
    (hr : Tendsto (fun x => ∑ p ∈ P x, (p:ℝ)⁻¹) l (𝓝 0)) :
    Tendsto (fun x => unitaryPopulation q I (unitaryResidual q (P x)) (c x) (X x) /
      unitaryVolume (X x)) l (𝓝 (unitaryScalar q a b S)) := by
  obtain ⟨C,hc,hb⟩ := unitary_boxes_bound q I h
  have ht := unitary_vary_classes q I (unitary_scalar q I h hi hs) c hx
  have hm := ht.sub (hr.const_mul (((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ) * C))
  rw [mul_zero,sub_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm ht ?_ ?_
  · filter_upwards [hx.eventually (eventually_ge_atTop (fun _ : ι => (1:ℝ)))] with x hy
    exact sub_le_comm.mp (unitary_residual_bound q I hs hb hc (P x) (hP x) (c x)
      (X x) (fun i => zero_lt_one.trans_le (hy i)))
  · filter_upwards [hx.eventually (eventually_ge_atTop (fun _ : ι => (1:ℝ)))] with x hy
    exact div_le_div_of_nonneg_right (unitary_population_mono q I (fun _ hJ => hJ.1) _ _)
      (unitary_volume_pos (X := X x) fun i => zero_lt_one.trans_le (hy i)).le

include h hp hi hs in
theorem unitary_prime_weight :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X in atTop, ∀ (c : UnitaryLabels q) (p : ℕ), p.Prime →
      unitaryWeight q I (fun J => p ∣ unitaryTupleNorm q J) c X ≤ C / p := by
  obtain ⟨C,hc,hb⟩ := unitary_boxes_bound q I h
  let d := ((∑ i, Module.finrank ℚ (K i) : ℕ) : ℝ)
  have hn := half_pos (unitary_scalar_pos q I hp hi S)
  refine ⟨d*C / (unitaryScalar q a b S / 2), by dsimp [d]; positivity, ?_⟩
  filter_upwards [unitary_scalar_lower q I h hp hi hs,
    eventually_ge_atTop (fun _ : ι => (1:ℝ))] with X hl hx
  have hx' := fun i => zero_lt_one.trans_le (hx i)
  have hv := unitary_volume_pos (X := X) hx'
  intro c p hpr
  unfold unitaryWeight
  rw [div_le_iff₀ ((mul_pos hn hv).trans (hl c))]
  refine (unitary_population_mono q I (fun _ hJ => hJ.1) _ _).trans
    ((unitary_prime_bound q I hs hpr hb hc c X hx').trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hl c).le (by dsimp [d]; positivity))
  dsimp only [d]
  apply le_of_eq
  rw [div_mul_eq_mul_div, ← mul_assoc, div_mul_cancel₀ _ hn.ne']

include h hp hi hs in
theorem unitary_log_weight :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X in atTop, ∀ (c : UnitaryLabels q) (B ν : ℝ), 1 ≤ B → 0 ≤ ν →
      (∑ p ∈ (Finset.range (⌊B ^ ν⌋₊ + 1)).filter Nat.Prime,
        Real.log p * unitaryWeight q I (fun J => p ∣ unitaryTupleNorm q J) c X) ≤
        C * (1 + ν * Real.log B) := by
  obtain ⟨C,hc,he⟩ := unitary_prime_weight q I h hp hi hs
  exact ⟨C * Real.log 4, by positivity, he.mono fun X hx c _ _ hb hn =>
    unitary_log_bound _ hc (hx c) hb hn⟩

end Manin
