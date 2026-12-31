import Manin.UnitaryResidual
import Manin.UnitaryPrescription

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

theorem unitary_marking_linear {p : ℕ} (hpr : p.Prime) (i : ι)
    (J : PrimeToIdeal (q i)) (hj : Prime J.val) (hn : Ideal.absNorm J.val = p) :
    ∃ v ∈ unitaryLinearPlaces K p, ∀ M : UnitaryTuple q, unitaryHits q v M ↔ J.val ∣ (M i).val := by
  let w : HeightOneSpectrum (𝓞 (K i)) := ⟨J.val, Ideal.isPrime_of_prime hj, J.property.1⟩
  refine ⟨⟨i,w⟩, Finset.mem_filter.mpr ⟨unitary_mem_places.mpr ?_,hn⟩,fun _ => Iff.rfl⟩
  apply (Nat.prime_dvd_prime_iff_eq (rationalPrimeBelow_prime w) hpr).mp
  rw [← hn]
  exact rationalPrimeBelow_dvd_absNorm w

omit [Fintype ι] in
theorem unitary_original_top {α : Type} {l : Filter α} (D : α → UnitaryTuple q)
    (X : α → ι → ℝ)
    (hx : Tendsto (fun x => unitaryDivScale q (D x) (X x)) l atTop) :
    Tendsto X l atTop := by
  refine tendsto_atTop_mono' l ?_ hx
  filter_upwards [hx.eventually (eventually_ge_atTop (fun _ : ι => (0:ℝ)))] with x hy
  intro i
  have hn := one_le_idealNorm (D x i)
  have he : unitaryDivScale q (D x) (X x) i * idealNorm (D x i) = X x i :=
    div_mul_cancel₀ _ (zero_lt_one.trans_le hn).ne'
  exact (le_mul_of_one_le_right (hy i) hn).trans_eq he

include h hp hi hs in
theorem unitary_div_weights {α : Type} {l : Filter α}
    (P : α → Finset ℕ) (hP : ∀ x, ∀ p ∈ P x, Nat.Prime p ∧ p ∉ S)
    (v : ∀ x, ↥(P x) → UnitaryPlace K)
    (hv : ∀ x p, v x p ∈ unitaryLinearPlaces K p.val)
    (c : α → UnitaryLabels q) (X : α → ι → ℝ)
    (hx : Tendsto (fun x => unitaryDivScale q (unitaryPrescription q (v x)) (X x)) l atTop)
    (hr : Tendsto (fun x => ∑ p ∈ P x, (p:ℝ)⁻¹) l (𝓝 0)) :
    Tendsto (fun x => unitaryWeight q I (fun J => ∀ p, unitaryHits q (v x p) J) (c x) (X x) /
      (∏ p ∈ P x, (p:ℝ)⁻¹)) l (𝓝 1) := by
  let D := fun x => unitaryPrescription q (v x)
  have ht := unitary_original_top q D X hx
  have hu := unitary_vary_classes q I (unitary_scalar q I h hi hs) c ht
  have hn := unitary_residual_limit q I h hi hs P (fun x p hp' => (hP x p hp').1)
    (fun x => unitaryDivClass q (D x) (c x)) hx hr
  have ha := unitary_scalar_pos q I hp hi S
  have hm := hn.div hu ha.ne'
  rw [div_self ha.ne'] at hm
  refine hm.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (fun _ : ι => (1:ℝ)))] with x hy
  have hvol := unitary_volume_pos (X := X x) fun i => zero_lt_one.trans_le (hy i)
  dsimp only [Pi.div_apply,unitaryWeight,unitaryResidual,unitaryFree,D]
  rw [unitary_prescription_population q I hs (hP x) (v x) (hv x),
    unitary_div_volume, unitary_prescription_norm q hs (hP x) (v x) (hv x),
    Nat.cast_prod,Finset.prod_inv_distrib]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  field_simp
  rfl

end Manin
