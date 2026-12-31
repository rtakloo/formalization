import Manin.UnitaryTuple

namespace Manin
open Filter Topology IsDedekindDomain NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
variable (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)

theorem unitary_tuple_norm_pos (D : UnitaryTuple q) : 0 < unitaryTupleNorm q D :=
  Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (D i).property.1)

theorem unitary_times_norm (D J : UnitaryTuple q) :
    unitaryTupleNorm q (unitaryTimes q D J) = unitaryTupleNorm q D * unitaryTupleNorm q J := by
  simp only [unitaryTupleNorm,unitaryTimes,narrowMul,map_mul,Finset.prod_mul_distrib]

omit [Fintype ι] in
theorem unitary_times_inj (D : UnitaryTuple q) : Function.Injective (unitaryTimes q D) :=
  fun _ _ h => funext fun i => (unitaryRayMultiply (D i)).injective (congrFun h i)

omit [Fintype ι] [∀ i, NumberField (K i)] in
theorem unitary_times_exists (D J : UnitaryTuple q) :
    (∀ i, (D i).val ∣ (J i).val) ↔ ∃ M, unitaryTimes q D M = J := by
  constructor
  · intro h
    choose M hM using h
    have hn (i : ι) : M i ≠ 0 := fun he => (J i).property.1 (by rw [hM,he,mul_zero]; rfl)
    have hc (i : ι) : IsCoprime (M i) (q i).val :=
      (J i).property.2.of_isCoprime_of_dvd_left ((hM i).symm ▸ dvd_mul_left (M i) (D i).val)
    exact ⟨fun i => ⟨M i,hn i,hc i⟩,funext fun i => Subtype.ext (hM i).symm⟩
  · rintro ⟨M,rfl⟩ i
    exact dvd_mul_right _ _

theorem unitary_div_volume (D : UnitaryTuple q) (X : ι → ℝ) :
    unitaryVolume (unitaryDivScale q D X) = unitaryVolume X / unitaryTupleNorm q D := by
  simp only [unitaryVolume,unitaryDivScale,idealNorm,unitaryTupleNorm,
    Nat.cast_prod,Finset.prod_div_distrib]

omit [Fintype ι] in
theorem unitary_div_top (D : UnitaryTuple q) :
    Tendsto (unitaryDivScale q D) atTop atTop := by
  refine tendsto_atTop.2 fun X => ?_
  filter_upwards [eventually_ge_atTop (fun i => X i * idealNorm (D i))] with Y h i
  exact (le_div_iff₀ (zero_lt_one.trans_le (one_le_idealNorm (D i)))).mpr (h i)

theorem unitary_population_division (D : UnitaryTuple q) (e : UnitaryTuple q → Prop)
    (c : UnitaryLabels q) (X : ι → ℝ) :
    unitaryPopulation q I (fun J => (∀ i, (D i).val ∣ (J i).val) ∧ e J) c X =
      unitaryPopulation q I (fun J => e (unitaryTimes q D J)) (unitaryDivClass q D c)
        (unitaryDivScale q D X) := by
  unfold unitaryPopulation
  congr 1
  symm
  have hm (J : UnitaryTuple q) : unitaryTimes q D J ∈ unitaryBoxes q I c X ↔
      J ∈ unitaryBoxes q I (unitaryDivClass q D c) (unitaryDivScale q D X) := by
    simp only [unitaryBoxes,Fintype.mem_piFinset,unitaryTimes,unitaryDivClass,
      unitaryDivScale,unitary_ray_multiply_mem]
  refine Finset.card_bij (fun J _ => unitaryTimes q D J) ?_
    (fun _ _ _ _ h => unitary_times_inj q D h) ?_
  · intro J h
    obtain ⟨hJ,he⟩ := Finset.mem_filter.mp h
    simp only [Finset.mem_filter]
    exact ⟨(hm J).mpr hJ,(unitary_times_exists q D _).mpr ⟨J,rfl⟩,he⟩
  · intro J h
    simp only [Finset.mem_filter] at h
    obtain ⟨hJ,hd,he⟩ := h
    obtain ⟨M,rfl⟩ := (unitary_times_exists q D J).mp hd
    exact ⟨M,Finset.mem_filter.mpr ⟨(hm M).mp hJ,he⟩,rfl⟩

theorem unitary_limit_division (D : UnitaryTuple q) (e f : UnitaryTuple q → Prop)
    (he : ∀ J, e (unitaryTimes q D J) ↔ f J) {A : ℝ} (hf : UnitaryLimit q I f A) :
    UnitaryLimit q I (fun J => (∀ i, (D i).val ∣ (J i).val) ∧ e J)
      (A / unitaryTupleNorm q D) := by
  intro c
  have ht := ((hf (unitaryDivClass q D c)).comp (unitary_div_top q D)).div_const
    (unitaryTupleNorm q D : ℝ)
  refine ht.congr' (.of_forall fun X => ?_)
  simp only [Function.comp_apply,unitary_population_division,unitary_div_volume,he]
  rw [div_div_eq_mul_div, div_right_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr
    (unitary_tuple_norm_pos q D).ne')]

end Manin
