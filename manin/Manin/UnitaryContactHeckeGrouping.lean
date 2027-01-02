import Manin.UnitaryHeckeLastContact
import Manin.UnitaryAdmissibleContact
import Manin.UnitaryResidueDomination

/-! Provisional A179. arXiv:2612.37749v1, §31, lines 7220–7243 and §32,
lines 7380–7394, 7470–7493 and 7495–7515. The last-contact law is on
individual contacts. Only the Hecke mixture uses its pushforward to double
cosets. The frame identity and the bound on the Hecke value are inputs. -/

namespace Manin

open Finset MeasureTheory

variable {A C X : Type} [Fintype A] [DecidableEq A] [Fintype C]

/-- The total last-contact weight of a double coset. -/
noncomputable def unitaryContactDoubleWeight (classOf : C → A) (ξ : C → ℝ) (a : A) : ℝ :=
  unitaryResiduePush classOf ξ a

/-- The grouped weights are a probability law. Grouping is exact for a test
that depends on the contact only through its double coset. -/
theorem unitary_contact_double_weights (classOf : C → A) (ξ : C → ℝ)
    (hξ : ∀ z, 0 ≤ ξ z) (htotal : ∑ z, ξ z = 1) :
    (∀ a, 0 ≤ unitaryContactDoubleWeight classOf ξ a) ∧
      (∑ a, unitaryContactDoubleWeight classOf ξ a) = 1 ∧
      ∀ f : A → ℝ, (∑ z, ξ z * f (classOf z)) =
        ∑ a, unitaryContactDoubleWeight classOf ξ a * f a := by
  refine ⟨fun a ↦ sum_nonneg fun z _ ↦ hξ z, ?_, fun f ↦ ?_⟩
  · exact (sum_fiberwise univ classOf ξ).trans htotal
  · rw [← sum_fiberwise univ classOf (fun z ↦ ξ z * f (classOf z))]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [unitaryContactDoubleWeight, unitaryResiduePush, sum_mul]
    exact sum_congr rfl fun z hz ↦ by rw [(mem_filter.mp hz).2]

/-- The operator with double-coset weights induced by the original contact law. -/
noncomputable def unitaryContactHeckeMixture (classOf : C → A) (ξ : C → ℝ)
    (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) : (X → ℝ) →ₗ[ℝ] (X → ℝ) :=
  ∑ a, unitaryContactDoubleWeight classOf ξ a • op a

variable {U V K L H G : Type} [Group U] [Group V] [Group K] [Group L] [Group H] [Group G]
  [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace K] [TopologicalSpace U]
  [MeasurableMul K] {μK : Measure K} [IsProbabilityMeasure μK] [μK.IsMulLeftInvariant]
  {cover : G →* H} {q : ℕ}

/-- At a recorded point the finite contact means, averaged with the original
weights, equal the Hecke value for the grouped mixture. -/
theorem unitary_hecke_grouped_contact_mean
    (localData : A → UnitaryHeckeSplitLocal U V K H G cover q)
    (red : K →* L) (Hplus : Subgroup L) (D : A → Type)
    [∀ a, Fintype (D a)] [∀ a, MulAction L (D a)]
    (base : ∀ a, D a) (hfix : ∀ a v, red ((localData a).t v) • base a = base a)
    (hcover : ∀ a u, red ((localData a).π u) ∈ Hplus)
    (horbit : ∀ a, Function.Surjective (fun k ↦ red k • base a))
    (hmeas : ∀ a d, MeasurableSet {k | red k • base a = d})
    (classOf : C → A) (ξ : C → ℝ) (hξ : ∀ z, 0 ≤ ξ z) (htotal : ∑ z, ξ z = 1)
    (insert : ∀ a, D a → X) (point : A → K → X)
    (hframe : ∀ a k, point a k = insert a (red k • base a))
    (x : X) (φ : X → ℝ) (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hoperator : ∀ a, op a φ x = ∫ k, φ (point a k) ∂μK) :
    (∀ a, MulAction.IsPretransitive Hplus (D a)) ∧
      (∑ z, ξ z * ((∑ d, φ (insert (classOf z) d)) / Fintype.card (D (classOf z)))) =
        unitaryContactHeckeMixture classOf ξ op φ x := by
  have hmix : unitaryContactHeckeMixture classOf ξ op φ x =
      ∑ a, unitaryContactDoubleWeight classOf ξ a * op a φ x := by
    simp only [unitaryContactHeckeMixture, LinearMap.sum_apply, LinearMap.smul_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨htrans, hmean⟩ := unitary_hecke_last_contact (μK := μK) localData red Hplus D
    base hfix hcover horbit hmeas insert point hframe x φ (unitaryContactDoubleWeight classOf ξ)
    (unitaryContactHeckeMixture classOf ξ op) op hoperator hmix
  exact ⟨htrans, ((unitary_contact_double_weights classOf ξ hξ htotal).2.2
    (fun a ↦ (∑ d, φ (insert a d)) / Fintype.card (D a))).trans hmean⟩

/-- The finite-mean hypothesis of cutoff removal at a fixed prime. The bound
on the grouped Hecke operator is needed only at retained records. -/
theorem unitary_hecke_grouped_record_mean {R : Type}
    (localData : A → UnitaryHeckeSplitLocal U V K H G cover q)
    (red : K →* L) (Hplus : Subgroup L) (D : A → Type)
    [∀ a, Fintype (D a)] [∀ a, MulAction L (D a)]
    (base : ∀ a, D a) (hfix : ∀ a v, red ((localData a).t v) • base a = base a)
    (hcover : ∀ a u, red ((localData a).π u) ∈ Hplus)
    (horbit : ∀ a, Function.Surjective (fun k ↦ red k • base a))
    (hmeas : ∀ a d, MeasurableSet {k | red k • base a = d})
    (classOf : C → A) (ξ : C → ℝ) (hξ : ∀ z, 0 ≤ ξ z) (htotal : ∑ z, ξ z = 1)
    (keep : R → Prop) [DecidablePred keep] (x : R → X)
    (insert : R → ∀ a, D a → X) (point : R → A → K → X)
    (hframe : ∀ r, keep r → ∀ a k, point r a k = insert r a (red k • base a))
    (φ : X → ℝ) (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hoperator : ∀ r, keep r → ∀ a, op a φ (x r) = ∫ k, φ (point r a k) ∂μK)
    (B : ℝ) (hB : 0 ≤ B)
    (hmean : ∀ r, keep r → unitaryContactHeckeMixture classOf ξ op φ (x r) ≤ B) :
    ∀ r, ∑ z, ξ z * ((∑ d : D (classOf z),
      if keep r then φ (insert r (classOf z) d) else 0) / Fintype.card (D (classOf z))) ≤ B := by
  intro r
  by_cases hr : keep r
  · have h := unitary_hecke_grouped_contact_mean (μK := μK) localData red Hplus D
      base hfix hcover horbit hmeas classOf ξ hξ htotal (insert r) (point r) (hframe r hr)
      (x r) φ op (hoperator r hr)
    simpa only [if_pos hr] using h.2.trans_le (hmean r hr)
  · simpa [hr] using hB

/-- The recorded convolution keeps every original contact and its weight.
Inside the insertion the inverse of the initial multiplier times the ordered
residue product acts on that contact. Records outside the restriction carry
the zero test. The independent Hecke estimate is used only on retained records. -/
theorem unitary_hecke_grouped_record_bound {R : Type} [Fintype R] [Fintype L] {m : ℕ}
    (localData : A → UnitaryHeckeSplitLocal U V K H G cover q)
    (red : K →* L) (Hplus : Subgroup L) (D : A → Type)
    [∀ a, Fintype (D a)] [∀ a, MulAction L (D a)]
    (base : ∀ a, D a) (hfix : ∀ a v, red ((localData a).t v) • base a = base a)
    (hcover : ∀ a u, red ((localData a).π u) ∈ Hplus)
    (horbit : ∀ a, Function.Surjective (fun k ↦ red k • base a))
    (hmeas : ∀ a d, MeasurableSet {k | red k • base a = d})
    (classOf : C → A) (contact : ∀ z, D (classOf z))
    (ξ : C → ℝ) (hξ : ∀ z, 0 ≤ ξ z) (htotal : ∑ z, ξ z = 1)
    (keep : R → Prop) [DecidablePred keep] (x : R → X)
    (insert : R → ∀ a, D a → X) (point : R → A → K → X)
    (hframe : ∀ r, keep r → ∀ a k, point r a k = insert r a (red k • base a))
    (φ : X → ℝ) (hφ : ∀ x, 0 ≤ φ x) (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (hoperator : ∀ r, keep r → ∀ a, op a φ (x r) = ∫ k, φ (point r a k) ∂μK)
    (ν : R → Fin m → L → ℝ) (y : R → L) (w : R → ℝ) (e B : ℝ)
    (hν : ∀ r b g, 0 ≤ ν r b g) (hmass : ∀ r b, ∑ g, ν r b g ≤ 1)
    (he : 0 ≤ e) (hflat : ∀ r, (∀ b, 0 < ∑ g, ν r b g) → ∀ g,
      |unitaryContactConvolution (ν r) g -
        unitaryContactProjection Hplus (unitaryContactConvolution (ν r)) g|
        ≤ e / Fintype.card L)
    (hw : ∀ r, 0 ≤ w r) (hwSum : ∑ r, w r = 1) (hB : 0 ≤ B)
    (hmean : ∀ r, keep r → unitaryContactHeckeMixture classOf ξ op φ (x r) ≤ B) :
    ∑ r, w r * ∑ z, ξ z * ∑ u : Fin m → L, (∏ b, ν r b (u b)) *
      (if keep r then
        φ (insert r (classOf z) ((y r * unitaryContactProduct u)⁻¹ • contact z)) else 0) ≤
      (1 + e) * B := by
  have htrans : ∀ (_r : R) (z : C), MulAction.IsPretransitive Hplus (D (classOf z)) :=
    fun _ z ↦ unitary_hecke_contact_transitive (localData (classOf z)).π
      (localData (classOf z)).t red Hplus (base (classOf z))
      (localData (classOf z)).factorization (hfix _) (hcover _) (horbit _)
  let f := fun (r : R) (z : C) (d : D (classOf z)) ↦
    if keep r then φ (insert r (classOf z) d) else 0
  have hf (r : R) (z : C) (d : D (classOf z)) : 0 ≤ f r z d := by
    by_cases hr : keep r <;> simp [f, hr, hφ]
  refine @unitary_contact_record_bound m R _ (fun _ ↦ C) _ (fun _ ↦ L) _ _
    (fun _ z ↦ D (classOf z)) _ _ (fun _ ↦ Hplus) htrans ν y (fun _ ↦ contact) f w
    (fun _ ↦ ξ) e B hν hmass hf he hflat hw hwSum (fun _ ↦ hξ) ?_
  exact unitary_hecke_grouped_record_mean (μK := μK) localData red Hplus D base hfix
    hcover horbit hmeas classOf ξ hξ htotal keep x insert point hframe φ op hoperator B hB hmean

/-- The admissible comparison at a fixed prime with the original tuple law.
The final record weight is its pushforward and the block law uses the prefix
projection. Each contact keeps its own weight through the ordered residue sum. -/
theorem unitary_hecke_grouped_admissible (n f : ℕ) {δ δ' η : ℝ}
    (hδ : 0 < δ) (hδ' : 0 < δ') (hs : δ + δ' < 1 / 12) (hη : 0 < η) :
    ∃ N : ℕ, ∀ {m : ℕ}, N ≤ m → ∀ (Q M : ℝ), 2 ≤ Q → M ≤ Q →
      ∀ {Ω R S : Type} {P : Fin m → Type} [Fintype Ω] [Fintype R] [DecidableEq R]
        [Fintype L] [DecidableEq L] [Group S] [Fintype S] [DecidableEq S]
        (localData : A → UnitaryHeckeSplitLocal U V K H G cover q)
        (red : K →* L) (Hplus : Subgroup L) (D : A → Type)
        [∀ a, Fintype (D a)] [∀ a, MulAction L (D a)]
        (base : ∀ a, D a) (_hfix : ∀ a v, red ((localData a).t v) • base a = base a)
        (_hcover : ∀ a u, red ((localData a).π u) ∈ Hplus)
        (_horbit : ∀ a, Function.Surjective (fun k ↦ red k • base a))
        (_hmeas : ∀ a d, MeasurableSet {k | red k • base a = d})
        (classOf : C → A) (contact : ∀ z, D (classOf z))
        (ξ : C → ℝ) (_hξ : ∀ z, 0 ≤ ξ z) (_htotal : ∑ z, ξ z = 1)
        (keep : R → Prop) [DecidablePred keep] (x : R → X)
        (insert : R → ∀ a, D a → X) (point : R → A → K → X)
        (_hframe : ∀ r, keep r → ∀ a k, point r a k = insert r a (red k • base a))
        (φ : X → ℝ) (_hφ : ∀ x, 0 ≤ φ x) (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ))
        (_hoperator : ∀ r, keep r → ∀ a, op a φ (x r) = ∫ k, φ (point r a k) ∂μK)
        [Hplus.Normal] (reduce : L →* S)
        (w : Ω → ℝ) (record : Ω → R) (residue : Ω → Fin m → L)
        (project : ∀ b, R → P b) (y : R → L) (B : ℝ),
        Q ≤ (q : ℝ) → (Fintype.card L : ℝ) ≤ M * (q : ℝ) ^ ((n : ℝ) * f) →
        UnitaryDyadicPair n (q : ℝ) η reduce → UnitaryDyadicTriple (q : ℝ) Hplus →
        (∀ ω, 0 ≤ w ω) → (∑ ω, w ω) = 1 → 0 ≤ B →
        (∀ r, keep r → unitaryContactHeckeMixture classOf ξ op φ (x r) ≤ B) →
        ∑ r, unitaryResiduePush record w r * ∑ z, ξ z * ∑ u : Fin m → L,
          (∏ b, unitaryResidueNu n δ δ' (q : ℝ) reduce
            (unitaryResidueMu w record residue project r b) (u b)) *
          (if keep r then
            φ (insert r (classOf z) ((y r * unitaryContactProduct u)⁻¹ • contact z))
          else 0) ≤ (1 + 2 * Q ^ (-1 / 4 : ℝ)) * B := by
  obtain ⟨N, hadm⟩ := unitary_admissible_contact n f hδ hδ' hs hη
  refine ⟨N, ?_⟩
  intro m hm Q M hQ hM Ω R S P _ _ _ _ _ _ _ _ localData red Hplus D _ _ base hfix
    hcover horbit hmeas classOf contact ξ hξ htotal keep _ x insert point hframe φ hφ op
    hoperator _ reduce w record residue project y B hq hsize hpair htriple hw hwSum hB hmean
  have htrans : ∀ (_r : R) (z : C), MulAction.IsPretransitive Hplus (D (classOf z)) :=
    fun _ z ↦ unitary_hecke_contact_transitive (localData (classOf z)).π
      (localData (classOf z)).t red Hplus (base (classOf z))
      (localData (classOf z)).factorization (hfix _) (hcover _) (horbit _)
  let test := fun (r : R) (z : C) (d : D (classOf z)) ↦
    if keep r then φ (insert r (classOf z) d) else 0
  have hf (r : R) (z : C) (d : D (classOf z)) : 0 ≤ test r z d := by
    by_cases hr : keep r <;> simp [test, hr, hφ]
  refine @hadm m hm Q M hQ hM R _ (fun _ ↦ L) (fun _ ↦ S) (fun _ ↦ C) _ _ _ _ _ _
    (fun _ z ↦ D (classOf z)) _ _ (fun _ ↦ (q : ℝ)) (fun _ ↦ reduce)
    (fun _ ↦ Hplus) _ htrans (unitaryResidueMu w record residue project) y (fun _ ↦ contact)
    test (unitaryResiduePush record w) (fun _ ↦ ξ) B (fun _ ↦ hq) (fun _ ↦ hsize)
    (fun _ ↦ hpair) (fun _ ↦ htriple)
    (fun _ _ _ ↦ div_nonneg (sum_nonneg fun ω _ ↦ hw ω) (sum_nonneg fun ω _ ↦ hw ω))
    ?_ hf (fun _ ↦ sum_nonneg fun ω _ ↦ hw ω)
    ((sum_fiberwise univ record w).trans hwSum) (fun _ ↦ hξ)
    (unitary_hecke_grouped_record_mean (μK := μK) localData red Hplus D base hfix
      hcover horbit hmeas classOf ξ hξ htotal keep x insert point hframe φ op hoperator B hB
      hmean)
  intro r hr b
  classical
  let fiber := univ.filter (fun ω ↦ project b (record ω) = project b r)
  have hpos : 0 < ∑ ω ∈ fiber, w ω := by
    refine hr.trans_le (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ ↦ hw ω)
    intro ω hω
    exact mem_filter.mpr ⟨mem_univ _, congrArg (project b) (mem_filter.mp hω).2⟩
  dsimp only [unitaryResidueMu]
  rw [← sum_div, sum_fiberwise fiber (fun ω ↦ residue ω b) w, div_self hpos.ne']

end Manin
