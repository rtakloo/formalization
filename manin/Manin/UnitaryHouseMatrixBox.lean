import Mathlib.NumberTheory.NumberField.House
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card

/-! Provisional A165. arXiv:2612.37749v1, §28, lines 6600–6615 and §31, lines 7343–7347.
Count integral matrices by their integer coordinates in an integral basis. A common
clearing bound gives a single insertion list for all residual records. The same count
bounds chart fibers using the quotient relation and a faithful representation. -/

namespace Manin

open NumberField Module

variable (F : Type*) [Field F] [NumberField F] (ι : Type*) [Fintype ι]

/-- The inverse basis matrix gives a uniform bound on all integer coordinates. -/
private theorem integral_coordinate_bound :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (x : 𝓞 F) (i : F →+* ℂ),
      |(((RingOfIntegers.basis F).reindex (equivReindex F).symm).repr x i : ℝ)| ≤
        c * house (algebraMap (𝓞 F) F x) := by
  classical
  have h := house.basis_repr_norm_le_const_mul_house F
  simp only [Basis.repr_reindex, Finsupp.mapDomain_equiv_apply, integralBasis_repr_apply,
    eq_intCast, Rat.cast_intCast, Complex.norm_intCast, Int.cast_abs] at h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (x : 𝓞 F) (i : F →+* ℂ),
      |(((RingOfIntegers.basis F).reindex (equivReindex F).symm).repr x i : ℝ)| ≤
        c * house (algebraMap (𝓞 F) F x) := ⟨_, h⟩
  exact ⟨max 1 c, le_max_left .., fun x i ↦ (hc x i).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (house_nonneg _))⟩

/-- Count the possible integral entries in one house ball. -/
private theorem integral_entry_box :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∃ S : Finset (𝓞 F),
      (∀ x : 𝓞 F, house (algebraMap (𝓞 F) F x) ≤ H → x ∈ S) ∧
      (S.card : ℝ) ≤ (C * H) ^ finrank ℚ F := by
  classical
  obtain ⟨c, hc, hcoord⟩ := integral_coordinate_bound F
  refine ⟨2 * c + 1, by linarith, fun H hH ↦ ?_⟩
  let b := (RingOfIntegers.basis F).reindex (equivReindex F).symm
  let n := ⌊c * H⌋
  let I := Finset.Icc (-n) n
  let A := Fintype.piFinset fun _ : F →+* ℂ ↦ I
  refine ⟨A.image b.equivFun.symm, fun x hx ↦ ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨b.equivFun x, Fintype.mem_piFinset.mpr fun i ↦ ?_,
      b.equivFun.symm_apply_apply x⟩
    have h := (hcoord x i).trans (mul_le_mul_of_nonneg_left hx (by linarith))
    rw [abs_le] at h
    rw [Finset.mem_Icc, neg_le, Int.le_floor, Int.le_floor, Int.cast_neg]
    exact ⟨neg_le.mp h.1, h.2⟩
  · have hn : 0 ≤ n := Int.floor_nonneg.mpr (mul_nonneg (by linarith) (by linarith))
    have hI : (I.card : ℝ) ≤ (2 * c + 1) * H := by
      have he : (I.card : ℤ) = n + 1 - (-n) := Int.card_Icc_of_le (-n) n (by omega)
      have hf : (n : ℝ) ≤ c * H := Int.floor_le _
      rw [← Int.cast_natCast, he]
      push_cast
      linarith
    calc
      _ ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = (I.card : ℝ) ^ finrank ℚ F := by
        simp [A, Fintype.card_piFinset, Embeddings.card]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hI _

/-- A single box for all integral matrices of bounded entry house. -/
theorem unitary_house_matrix_box :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ H : ℝ, 1 ≤ H → ∃ B : Finset (Matrix ι ι (𝓞 F)),
      (∀ A : Matrix ι ι (𝓞 F), (∀ i j, house (algebraMap (𝓞 F) F (A i j)) ≤ H) → A ∈ B) ∧
      (B.card : ℝ) ≤ (C * H) ^ (finrank ℚ F * Fintype.card ι ^ 2) := by
  classical
  obtain ⟨C, hC, hbox⟩ := integral_entry_box F
  refine ⟨C, hC, fun H hH ↦ ?_⟩
  obtain ⟨S, hmem, hcard⟩ := hbox H hH
  let T := Fintype.piFinset fun _ : ι × ι ↦ S
  let mat := fun f : ι × ι → 𝓞 F ↦ Matrix.of fun i j ↦ f (i, j)
  refine ⟨T.image mat, fun A hA ↦ ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨fun p ↦ A p.1 p.2,
      Fintype.mem_piFinset.mpr fun p ↦ hmem _ (hA p.1 p.2), rfl⟩
  · calc
      _ ≤ (T.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ = (S.card : ℝ) ^ (Fintype.card ι ^ 2) := by
        simp [T, Fintype.card_piFinset, sq]
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hcard _

variable {G : Type*}

/-- A common positive integer clears the entries of each eligible matrix. The
representation is faithful, so the cleared matrices distinguish the elements. -/
theorem unitary_house_cleared_list (ρ : G → Matrix ι ι F) (hρ : Function.Injective ρ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℕ, 0 < d → ∀ H : ℝ, 1 ≤ H → ∃ L : Finset G,
      (∀ x : G, (∀ i j, ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = (d : F) * ρ x i j) →
        (∀ i j, house (ρ x i j) ≤ H) → x ∈ L) ∧
      (L.card : ℝ) ≤ (C * ((d : ℝ) * H)) ^ (finrank ℚ F * Fintype.card ι ^ 2) := by
  classical
  obtain ⟨C, hC, hbox⟩ := unitary_house_matrix_box F ι
  refine ⟨C, hC, fun d hd H hH ↦ ?_⟩
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  obtain ⟨B, hmem, hcard⟩ := hbox (d * H) (one_le_mul_of_one_le_of_one_le hd' hH)
  let S := {x : G | (∀ i j, ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = (d : F) * ρ x i j) ∧
    ∀ i j, house (ρ x i j) ≤ H}
  have hclear : ∀ x ∈ S, ∀ i j, ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = (d : F) * ρ x i j :=
    fun _ hx ↦ hx.1
  choose! a ha using hclear
  let A := fun x ↦ Matrix.of (a x)
  have hmap : Set.MapsTo A S (B : Set (Matrix ι ι (𝓞 F))) := by
    intro x hx
    apply hmem
    intro i j
    change house (algebraMap (𝓞 F) F (a x i j)) ≤ _
    rw [ha x hx i j]
    refine (house_mul_le _ _).trans ?_
    rw [show house (d : F) = (d : ℝ) by simpa using house_intCast (K := F) (d : ℤ)]
    exact mul_le_mul_of_nonneg_left (hx.2 i j) (by positivity)
  have hinj : Set.InjOn A S := by
    intro x hx y hy he
    apply hρ
    ext i j
    apply mul_left_cancel₀ (show (d : F) ≠ 0 by exact_mod_cast hd.ne')
    rw [← ha x hx i j, ← ha y hy i j]
    exact congrArg (algebraMap (𝓞 F) F) (congrFun (congrFun he i) j)
  have hs := B.finite_toSet.finite_of_encard_le (Set.encard_le_encard_of_injOn hmap hinj)
  refine ⟨hs.toFinset, fun x hx hy ↦ hs.mem_toFinset.mpr ⟨hx, hy⟩, ?_⟩
  have hle := Set.ncard_le_ncard_of_injOn A hmap hinj B.finite_toSet
  rw [Set.ncard_eq_toFinset_card S hs, Set.ncard_coe_Finset] at hle
  exact (Nat.cast_le.mpr hle).trans hcard

/-- One list covers every insertion for every residual record. The denominator
may depend on the prime, but the list uses only the fixed data and scale. -/
theorem unitary_house_insertion_list (ρ : G → Matrix ι ι F) (hρ : Function.Injective ρ)
    {N : ℕ} (hN : 0 < N) (a b : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ R : ℝ, 1 ≤ R → ∃ L : Finset G,
      (∀ (p : ℕ) (x : G), 0 < p → (p : ℝ) ≤ 2 * R →
        (∀ i j, ∃ y : 𝓞 F, algebraMap (𝓞 F) F y = ((N * p ^ a : ℕ) : F) * ρ x i j) →
        (∀ i j, house (ρ x i j) ≤ B * R ^ b) → x ∈ L) ∧
      (L.card : ℝ) ≤ M * R ^ (1 + (a + b) * (finrank ℚ F * Fintype.card ι ^ 2)) := by
  classical
  obtain ⟨C, hC, hlist⟩ := unitary_house_cleared_list F ι ρ hρ
  let k := finrank ℚ F * Fintype.card ι ^ 2
  let D := C * ((N : ℝ) * 2 ^ a * B)
  have hD : 1 ≤ D := by
    have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
    exact one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hn (one_le_pow₀ (by norm_num))) hB)
  refine ⟨2 * D ^ k, one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hD),
    fun R hR ↦ ?_⟩
  let P := Finset.Icc 1 ⌊2 * R⌋₊
  have hP : (P.card : ℝ) ≤ 2 * R := by
    simp only [P, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by linarith)
  have hH := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (n := b) hR)
  have hp (p : ℕ) (hp : p ∈ P) : 0 < p ∧ (p : ℝ) ≤ 2 * R := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hp
    exact ⟨hl, (Nat.le_floor_iff (by linarith)).mp hu⟩
  choose! L hmem hcard using fun p hp' ↦
    hlist (N * p ^ a) (Nat.mul_pos hN (pow_pos (hp p hp').1 a)) _ hH
  refine ⟨P.biUnion L, fun p x hpos hbound hc hh ↦ ?_, ?_⟩
  · have hp' : p ∈ P := Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor hbound⟩
    exact Finset.mem_biUnion.mpr ⟨p, hp', hmem p hp' x hc hh⟩
  · calc
      _ ≤ ∑ p ∈ P, ((L p).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := P) (t := L))
      _ ≤ ∑ _p ∈ P, (D * R ^ (a + b)) ^ k := by
        refine Finset.sum_le_sum fun p hp' ↦ (hcard p hp').trans ?_
        apply pow_le_pow_left₀ (by positivity)
        push_cast
        calc
          _ ≤ C * ((N : ℝ) * (2 * R) ^ a * (B * R ^ b)) := by
            gcongr
            exact (hp p hp').2
          _ = _ := by unfold D; rw [mul_pow, pow_add]; ring
      _ = (P.card : ℝ) * (D * R ^ (a + b)) ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * R * (D * R ^ (a + b)) ^ k :=
        mul_le_mul_of_nonneg_right hP (pow_nonneg (mul_nonneg (by linarith) (by positivity)) _)
      _ = 2 * D ^ k * R ^ (1 + (a + b) * k) := by
        rw [mul_pow, pow_add R 1, pow_one, pow_mul R (a + b)]
        ring

/-- The chart fiber injects into the subgroup intersection by fixing one point
of the fiber. The quotient relation is the input that puts each ratio in Γ. -/
theorem unitary_house_chart_fiber [Group G] {X : Type*} (Γ : Subgroup G)
    (Ω : Set G) (g : G) (π : G → X)
    (hquot : ∀ u ∈ Ω, ∀ v ∈ Ω, π u = π v → g⁻¹ * (u⁻¹ * v) * g ∈ Γ)
    (x : X) :
    let T := {γ : Γ | ∃ u ∈ Ω, ∃ v ∈ Ω, (γ : G) = g⁻¹ * (u⁻¹ * v) * g}
    let S := {u ∈ Ω | π u = x}
    T.Finite → S.Finite ∧ S.ncard ≤ T.ncard := by
  intro T S hT
  by_cases hs : S.Nonempty
  · obtain ⟨u, hu⟩ := hs
    let f := fun v : G ↦ g⁻¹ * (u⁻¹ * v) * g
    have hmap : Set.MapsTo f S (Subtype.val '' T) := by
      intro v hv
      exact ⟨⟨f v, hquot u hu.1 v hv.1 (hu.2.trans hv.2.symm)⟩,
        ⟨u, hu.1, v, hv.1, rfl⟩, rfl⟩
    have hinj : Set.InjOn f S := by
      intro v _ w _ he
      exact mul_left_cancel (mul_left_cancel (mul_right_cancel he))
    have ht := hT.image (Subtype.val : Γ → G)
    refine ⟨ht.finite_of_encard_le (Set.encard_le_encard_of_injOn hmap hinj), ?_⟩
    have hle := Set.ncard_le_ncard_of_injOn f hmap hinj ht
    rwa [Set.ncard_image_of_injOn Subtype.val_injective.injOn] at hle
  · rw [Set.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- The fixed denominator and quadratic house bound give the same polynomial
bound for the subgroup intersection and every chart fiber. -/
theorem unitary_house_chart_multiplicity [Group G] {X : Type*} (Γ : Subgroup G)
    (ρ : Γ → Matrix ι ι F) (hρ : Function.Injective ρ)
    {N : ℕ} (hN : 0 < N) {B : ℝ} (hB : 1 ≤ B) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (R : ℝ), 1 ≤ R → ∀ (Ω : Set G) (g : G) (π : G → X),
      (∀ u ∈ Ω, ∀ v ∈ Ω, π u = π v → g⁻¹ * (u⁻¹ * v) * g ∈ Γ) →
      (∀ γ : Γ, ∀ i j, ∃ y : 𝓞 F, algebraMap (𝓞 F) F y = (N : F) * ρ γ i j) →
      (∀ u ∈ Ω, ∀ v ∈ Ω, ∀ γ : Γ, (γ : G) = g⁻¹ * (u⁻¹ * v) * g →
        ∀ i j, house (ρ γ i j) ≤ B * R ^ 2) →
      let T := {γ : Γ | ∃ u ∈ Ω, ∃ v ∈ Ω, (γ : G) = g⁻¹ * (u⁻¹ * v) * g}
      T.Finite ∧ (T.ncard : ℝ) ≤ M * R ^ (2 * (finrank ℚ F * Fintype.card ι ^ 2)) ∧
        ∀ x : X, {u ∈ Ω | π u = x}.Finite ∧ {u ∈ Ω | π u = x}.ncard ≤ T.ncard := by
  obtain ⟨C, hC, hlist⟩ := unitary_house_cleared_list F ι ρ hρ
  let k := finrank ℚ F * Fintype.card ι ^ 2
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hD := one_le_mul_of_one_le_of_one_le hC (one_le_mul_of_one_le_of_one_le hn hB)
  refine ⟨(C * (N * B)) ^ k, one_le_pow₀ hD, fun R hR Ω g π hquot hc hh ↦ ?_⟩
  intro T
  obtain ⟨L, hmem, hcard⟩ := hlist N hN (B * R ^ 2)
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hR))
  have hsub : T ⊆ (L : Set Γ) := by
    rintro γ ⟨u, hu, v, hv, he⟩
    exact hmem γ (hc γ) (hh u hu v hv γ he)
  have ht := L.finite_toSet.subset hsub
  refine ⟨ht, ?_, fun x ↦ unitary_house_chart_fiber Γ Ω g π hquot x ht⟩
  have hle := Set.ncard_le_ncard hsub L.finite_toSet
  rw [Set.ncard_coe_Finset] at hle
  refine (Nat.cast_le.mpr hle).trans (hcard.trans_eq ?_)
  rw [← mul_assoc (N : ℝ), ← mul_assoc C, mul_pow, pow_mul R 2]

end Manin
