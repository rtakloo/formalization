import Manin.UnitaryContactParam
import Manin.UnitaryActualCuspCombine

/-! Provisional A119. Proposition 27.1, arXiv:2612.37749v1, §27 lines 6431–6443.

The input losses are the nonnegative parts of the local terms in the forcing
inequality. The margin, gap and height estimates giving their lower bound,
and the local comparison giving the cap, are separate geometric inputs.
For each squarefree tuple the selected primes determine a labelled insertion
and a residual tuple. The deleted lattice and the event cover remain separate.
-/

namespace Manin

/-- Choose one large deficient prime when available. Otherwise a subset of
least cardinality reaching the threshold has product strictly below its square,
since removing any one member drops the product below the threshold. -/
theorem unitary_cusp_select_primes (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime)
    {B δ D : ℝ} (hB : 1 < B) (hδ : 0 < δ) (hD : 0 < D)
    (a : ℕ → ℝ) (ha : ∀ p ∈ T, 0 ≤ a p ∧ a p ≤ D * Real.log (p : ℝ))
    (hforce : δ * D * Real.log B ≤ ∑ p ∈ T, a p) :
    ∃ P : Finset ℕ, P.Nonempty ∧ (∀ p ∈ P, p ∈ T ∧ 0 < a p) ∧
      B ^ δ ≤ (∏ p ∈ P, (p : ℝ)) ∧
      ((∃ p ∈ P, B ^ δ ≤ (p : ℝ)) → P.card = 1) ∧
      (¬(∃ p ∈ P, B ^ δ ≤ (p : ℝ)) → (∏ p ∈ P, (p : ℝ)) < B ^ (2 * δ)) := by
  let U := T.filter fun p ↦ 0 < a p
  have hu : ∀ p ∈ U, p ∈ T ∧ 0 < a p := fun _ h ↦ Finset.mem_filter.mp h
  by_cases hlarge : ∃ p ∈ U, B ^ δ ≤ (p : ℝ)
  · obtain ⟨p, hpU, hbig⟩ := hlarge
    refine ⟨{p}, Finset.singleton_nonempty p, ?_, ?_, fun _ ↦ by simp, ?_⟩
    · exact fun r hr ↦ (Finset.mem_singleton.mp hr).symm ▸ hu p hpU
    · rwa [Finset.prod_singleton]
    · exact fun h ↦ (h ⟨p, Finset.mem_singleton_self p, hbig⟩).elim
  have hsum : ∑ p ∈ U, a p = ∑ p ∈ T, a p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hpT ↦ ?_
    split
    · rfl
    · exact le_antisymm (ha p hpT).1 (le_of_not_gt ‹¬0 < a p›)
  have hpos (p : ℕ) (h : p ∈ U) : 0 < (p : ℝ) := by
    exact_mod_cast (hp p (hu p h).1).pos
  have hb := zero_lt_one.trans hB
  have hprod : B ^ δ ≤ ∏ p ∈ U, (p : ℝ) := by
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hb δ) (Finset.prod_pos hpos),
      Real.log_rpow hb, Real.log_prod _ _ (fun p h ↦ (hpos p h).ne')]
    apply le_of_mul_le_mul_left _ hD
    rw [Finset.mul_sum, show D * (δ * Real.log B) = δ * D * Real.log B by ring]
    exact (hforce.trans_eq hsum.symm).trans (Finset.sum_le_sum fun p h ↦ (ha p (hu p h).1).2)
  let V := U.powerset.filter fun (P : Finset ℕ) ↦ B ^ δ ≤ ∏ p ∈ P, (p : ℝ)
  have hV : V.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self U, hprod⟩⟩
  obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image V Finset.card hV
  obtain ⟨hsub, hbound⟩ := Finset.mem_filter.mp hP
  have hPU := Finset.mem_powerset.mp hsub
  have hne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.prod_empty] at hbound
    exact (Real.one_lt_rpow hB hδ).not_le hbound
  refine ⟨P, hne, fun p h ↦ hu p (hPU h), hbound, ?_, fun _ ↦ ?_⟩
  · rintro ⟨p, h, hbig⟩
    exact (hlarge ⟨p, hPU h, hbig⟩).elim
  obtain ⟨p, hpP⟩ := hne
  have hsmall : (p : ℝ) < B ^ δ := lt_of_not_ge fun h ↦ hlarge ⟨p, hPU hpP, h⟩
  have herase : (∏ r ∈ P.erase p, (r : ℝ)) < B ^ δ := by
    apply lt_of_not_ge
    intro h
    have he : P.erase p ∈ V := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset p P).trans hPU), h⟩
    exact (Finset.card_erase_lt_of_mem hpP).not_le (hmin _ he)
  rw [two_mul, Real.rpow_add hb, ← Finset.mul_prod_erase P (fun r ↦ (r : ℝ)) hpP]
  exact (mul_lt_mul_of_pos_left herase (hpos p (hPU hpP))).trans
    (mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hb δ))

open NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) {S : Finset ℕ}
    (hs : ∀ i, UnitaryRaySupport (q i) S)

include hs in
/-- Restrict the full contact parametrization to the selected primes. The
residual tuple avoids all inserted primes, and the branch conditions have
the form used by the cusp insertion and combination estimates. -/
theorem unitary_actual_cusp_select (J : UnitaryTuple q) (hf : unitaryFree q J)
    {B δ D : ℝ} (hB : 1 < B) (hδ : 0 < δ) (hD : 0 < D)
    (a : ℕ → ℝ) (ha : ∀ p ∈ (unitaryTupleNorm q J).primeFactors,
      0 ≤ a p ∧ a p ≤ D * Real.log (p : ℝ))
    (hforce : δ * D * Real.log B ≤ ∑ p ∈ (unitaryTupleNorm q J).primeFactors, a p) :
    ∃ y : Σ _ : UnitaryTuple q, UnitaryCuspInsertion K,
      unitaryCuspEligible q S y.1 y.2 ∧
      J = unitaryTimes q (unitaryPrescription q y.2.2) y.1 ∧
      (∀ p ∈ y.2.1, p ∈ (unitaryTupleNorm q J).primeFactors ∧ 0 < a p) ∧
      B ^ δ ≤ (∏ p ∈ y.2.1, (p : ℝ)) ∧
      (unitaryCuspHasLarge B δ y.2 → y.2.1.card = 1) ∧
      (¬unitaryCuspHasLarge B δ y.2 → (∏ p ∈ y.2.1, (p : ℝ)) < B ^ (2 * δ)) := by
  let T := (unitaryTupleNorm q J).primeFactors
  have hsup := unitary_contact_support q hs J hf
  have hp : ∀ p ∈ T, p.Prime ∧ p ∉ S := fun p h ↦ ⟨(hsup p h).1, (hsup p h).2.1⟩
  obtain ⟨P, hne, hP, hbound, hlarge, hsmall⟩ :=
    unitary_cusp_select_primes T (fun p h ↦ (hp p h).1) hB hδ hD a ha hforce
  obtain ⟨w, ⟨hw, hwJ⟩, _⟩ := unitary_contact_parameter q hs J hf rfl hsup
  have hh := (unitary_prescription_dvd q hs hp w hw J).mp (fun i ↦ by rw [hwJ])
  let v : ↥P → UnitaryPlace K := fun p ↦ w ⟨p.val, (hP p.val p.property).1⟩
  have hv : ∀ p, v p ∈ unitaryLinearPlaces K p.val := fun p ↦ hw ⟨p.val, (hP p.val p.property).1⟩
  have hpP : ∀ p ∈ P, p.Prime ∧ p ∉ S := fun p h ↦ hp p (hP p h).1
  have hd := (unitary_prescription_dvd q hs hpP v hv J).mpr
    fun p ↦ hh ⟨p.val, (hP p.val p.property).1⟩
  obtain ⟨M, hM⟩ := (unitary_times_exists q _ J).mp hd
  have hr : unitaryResidual q P M :=
    (unitary_prescription_free q hs hpP v hv M).mp (hM.symm ▸ hf)
  exact ⟨⟨M, ⟨P, v⟩⟩, ⟨hne, hpP, hv, hr⟩, hM.symm, hP, hbound, hlarge, hsmall⟩

end Manin
