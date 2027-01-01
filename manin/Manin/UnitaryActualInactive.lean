import Manin.UnitaryActualEuler
import Manin.UnitaryActualNarrow
import Manin.UnitaryActualIdele

/-! §3, Lemma 3.3, Steps 1–2 (v1 lines 1470–1560). The finite set `J` is
the active set `I′`. Each omitted coordinate has a single unit atom at
zero, mean zero and no Euler factors. The support restriction is still
on the active ideals. The local geometric law and the limit of translated
volumes are separate questions. -/

namespace Manin

open NumberField IsDedekindDomain MeasureTheory
open scoped Classical nonZeroDivisors BoundedContinuousFunction

variable {I : Type} [DecidableEq I] (J : Finset I)

/-- Extend a family on the active labels by a common value on the complement. -/
noncomputable def unitaryInactiveExtend {A : Type*} (a : J → A) (b : A) (i : I) : A :=
  if hi : i ∈ J then a ⟨i, hi⟩ else b

/-- The full index carries one copy of `Unit` for each inactive coordinate. -/
noncomputable def unitaryInactiveIndex (T : J → Type) := unitaryInactiveExtend J T Unit

variable {J} {T : J → Type}

private theorem inactive_index_eq_aux (i : J) :
    unitaryInactiveIndex J T i = T i := dif_pos i.property

/-- Restrict a full tuple to its active coordinates. -/
noncomputable def unitaryInactiveTuple (T : J → Type) :
    (∀ i, unitaryInactiveIndex J T i) ≃ (∀ i, T i) := by
  let f := fun (x : ∀ i, unitaryInactiveIndex J T i) (i : J) ↦
    cast (inactive_index_eq_aux i) (x i)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    funext i
    by_cases hi : i ∈ J
    · exact (Equiv.cast (inactive_index_eq_aux (T := T) ⟨i, hi⟩)).injective
        (congrFun h ⟨i, hi⟩)
    · have e : unitaryInactiveIndex J T i = Unit := dif_neg hi
      exact (Equiv.cast e).injective (Subsingleton.elim _ _)
  · intro a
    let x : ∀ i, unitaryInactiveIndex J T i := fun i ↦
      if hi : i ∈ J then cast (inactive_index_eq_aux (T := T) ⟨i, hi⟩).symm (a ⟨i, hi⟩)
      else cast (show unitaryInactiveIndex J T i = Unit from dif_neg hi).symm ()
    refine ⟨x, ?_⟩
    funext i
    simp only [f, x, dif_pos i.property, cast_cast, cast_eq]

/-- Extend a coordinate function by a constant on the inactive atom. -/
noncomputable def unitaryInactiveValue {A : Type*} (a : ∀ i, T i → A) (b : A)
    (i : I) : unitaryInactiveIndex J T i → A :=
  if hi : i ∈ J then fun x ↦ a ⟨i, hi⟩ (cast (inactive_index_eq_aux ⟨i, hi⟩) x)
  else fun _ ↦ b

variable [Fintype I]

/-- The full shift is the zero extension of the active shift, and the
coefficient is the original product over active ideals. -/
theorem unitary_actual_inactive_tuple (L : ∀ i, T i → ℝ) (w : ∀ i, T i → ℂ)
    (x : ∀ i, unitaryInactiveIndex J T i) :
    (fun i ↦ unitaryInactiveValue L 0 i (x i)) =
      unitaryInactiveExtend J (fun i ↦ L i (unitaryInactiveTuple T x i)) 0 ∧
    (∏ i, unitaryInactiveValue w 1 i (x i)) = ∏ i, w i (unitaryInactiveTuple T x i) := by
  constructor
  · funext i
    by_cases hi : i ∈ J
    · rw [unitaryInactiveValue, unitaryInactiveExtend, dif_pos hi, dif_pos hi]
      rfl
    · rw [unitaryInactiveValue, unitaryInactiveExtend, dif_neg hi, dif_neg hi]
  · rw [← Finset.prod_subset (s₁ := J) (s₂ := Finset.univ) (Finset.subset_univ J)
      (fun i _ hi ↦ by simp only [unitaryInactiveValue, dif_neg hi])]
    rw [Finset.prod_subtype J (fun _ ↦ Iff.rfl)]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [unitaryInactiveValue, dif_pos i.property]
      rfl

variable {F : Type} [Field F] [NumberField F]
    {K : J → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Algebra F (K i)]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    {q : ∀ i, (Ideal (𝓞 (K i)))⁰} {e : ∀ i, Ideal (𝓞 (K i)) → ℕ}
    (hq : ∀ i, (q i).val = ∏ P ∈ unitaryActualPrimes (K i) S, P ^ e i P)
    (he : ∀ i, ∀ P ∈ unitaryActualPrimes (K i) S, 0 < e i P)
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (χ : ∀ i, NarrowIdele (K i) →* ℂ)

noncomputable def unitaryInactiveRow : I → PrimeRow :=
  unitaryInactiveExtend J
    (unitaryActualEulerRow hq he hcov (fun i ↦ narrowIdealWeight (χ i))) missingRow

noncomputable def unitaryInactiveLog :
    ∀ i, unitaryInactiveIndex J (fun j ↦ PrimeToIdeal (q j)) i → ℝ :=
  unitaryInactiveValue (fun _ A ↦ Real.log (idealNorm A)) 0

noncomputable def unitaryInactiveWeight :
    ∀ i, unitaryInactiveIndex J (fun j ↦ PrimeToIdeal (q j)) i → ℂ :=
  unitaryInactiveValue (fun i A ↦ narrowIdealWeight (χ i) A / (idealNorm A : ℂ)) 1

noncomputable def unitaryInactiveMean (S : Finset (HeightOneSpectrum (𝓞 F))) : I → ℂ :=
  unitaryInactiveExtend J (fun i ↦ if χ i = 1 then (unitaryActualResidueValue (K i) S : ℂ)
    else 0) 0

variable (hn : ∀ i x, ‖χ i x‖ = 1) (h : ∀ i, UnitaryActualNarrowResult S V (q i) (χ i))

private theorem inactive_expansion_aux {U B : Type} {r : PrimeRow} {b : ℕ → ℝ}
    {L : B → ℝ} {w : B → ℂ} (g : U = B) (hr : RowExpansion b r L w) :
    RowExpansion b r (fun x ↦ L (cast g x)) (fun x ↦ w (cast g x)) := by
  subst U
  exact hr

include hV hn h in
omit [Fintype I] in
/-- Use the actual modulus of each active label, including its conductor
powers. The same rows carry both the mean and the explicit ideal expansion. -/
theorem unitary_actual_inactive_rows (i : I) :
    ValidRow (placeNorm V) (unitaryInactiveRow hq he hcov χ i) (unitaryInactiveMean χ S i) ∧
    RowBounds (unitaryInactiveRow hq he hcov χ i) ∧
    RowExpansion (placeNorm V) (unitaryInactiveRow hq he hcov χ i)
      (unitaryInactiveLog (q := q) i) (unitaryInactiveWeight (q := q) χ i) := by
  by_cases hi : i ∈ J
  · let j : J := ⟨i, hi⟩
    obtain ⟨hQ, hr⟩ := (h j).2.2.2.2.2.2
    have hb := fun A : PrimeToIdeal (q j) ↦ (unitary_weight_norm (hn j) A).le
    have hx := rowExpansion_ideal hV hQ (unitary_weight_multiplicative (χ j)) hb (h j).2.2.1
    simp only [unitaryInactiveRow, unitaryInactiveMean, unitaryInactiveExtend,
      unitaryInactiveLog, unitaryInactiveWeight, unitaryInactiveValue, dif_pos hi]
    have hx' := inactive_expansion_aux (inactive_index_eq_aux (T := fun j ↦ PrimeToIdeal (q j)) j) hx
    exact ⟨hr, rowBounds_arithmetic hQ hb, hx'⟩
  · simp only [unitaryInactiveRow, unitaryInactiveMean, unitaryInactiveExtend,
      unitaryInactiveLog, unitaryInactiveWeight, unitaryInactiveValue, dif_neg hi]
    have g : unitaryInactiveIndex J (fun j ↦ PrimeToIdeal (q j)) i = Unit := dif_neg hi
    exact ⟨validRow_missing _, rowBounds_missing, inactive_expansion_aux g (rowExpansion_missing _)⟩

include hV hn h in
/-- The global indexing uses every label and the prescribed inactive atoms. -/
theorem unitary_actual_inactive_indexing :
    let r := unitaryInactiveRow hq he hcov χ
    EulerIndexing (fun (x : ∀ i, unitaryInactiveIndex J (fun j ↦ PrimeToIdeal (q j)) i) i ↦
      unitaryInactiveLog (q := q) i (x i))
      (fun x ↦ ∏ i, unitaryInactiveWeight (q := q) χ i (x i))
      (placeCount (fun i ↦ (r i).primes)) (atPlace (rowShift (placeNorm V) r))
      (atPlace (fun i ↦ rowWeight (placeNorm V) (r i))) :=
  eulerIndexing_of_rows fun i ↦ (unitary_actual_inactive_rows hq he hV hcov χ hn h i).2.2

/-- Every full Euler slot is a unique active prime at the same place. -/
private noncomputable def inactive_primes_aux (r : J → PrimeRow) (v : ℕ) :
    (Σ i, (r i).primes v) ≃ (Σ i, (unitaryInactiveExtend J r missingRow i).primes v) := by
  let E (i : J) : (r i).primes v ≃ (unitaryInactiveExtend J r missingRow i).primes v :=
    Equiv.cast (congrArg (fun t : PrimeRow ↦ t.primes v)
      (show unitaryInactiveExtend J r missingRow i = r i from dif_pos i.property).symm)
  refine Equiv.ofBijective (fun p ↦ ⟨p.1.val, E p.1 p.2⟩) ⟨?_, ?_⟩
  · rintro ⟨i, P⟩ ⟨j, Q⟩ h
    have hij : i = j := Subtype.ext (congrArg Sigma.fst h)
    subst j
    exact congrArg (Sigma.mk i) ((E i).injective (Sigma.mk.inj_iff.mp h).2.eq)
  · rintro ⟨i, P⟩
    by_cases hi : i ∈ J
    · exact ⟨⟨⟨i, hi⟩, (E ⟨i, hi⟩).symm P⟩, congrArg (Sigma.mk i)
        ((E ⟨i, hi⟩).apply_symm_apply P)⟩
    · have h : unitaryInactiveExtend J r missingRow i = missingRow := dif_neg hi
      exact (cast (congrArg (fun t : PrimeRow ↦ t.primes v) h) P : Empty).elim

private noncomputable def inactive_slots_aux (r : J → PrimeRow) (v : ℕ) :
    Fin (placeCount (fun i ↦ (r i).primes) v) ≃
      Fin (placeCount (fun i ↦ (unitaryInactiveExtend J r missingRow i).primes) v) :=
  (Fintype.equivFin _).symm.trans ((inactive_primes_aux r v).trans (Fintype.equivFin _))

private theorem inactive_cast_aux (b : ℕ → ℝ) (v : ℕ) {r t : PrimeRow} (h : t = r)
    (P : r.primes v) :
    let Q := cast (congrArg (fun w : PrimeRow ↦ w.primes v) h.symm) P
    rowLog b t v Q = rowLog b r v P ∧ rowWeight b t v Q = rowWeight b r v P := by
  subst t
  exact ⟨rfl, rfl⟩

private theorem inactive_slot_data_aux (r : J → PrimeRow) (b : ℕ → ℝ) (v : ℕ)
    (k : Fin (placeCount (fun i ↦ (r i).primes) v)) :
    let t := unitaryInactiveExtend J r missingRow
    let d := inactive_slots_aux r v k
    atPlace (rowShift b t) v d = unitaryInactiveExtend J (atPlace (rowShift b r) v k) 0 ∧
      atPlace (fun i ↦ rowWeight b (t i)) v d = atPlace (fun i ↦ rowWeight b (r i)) v k := by
  obtain ⟨⟨i, P⟩, rfl⟩ := (Fintype.equivFin (Σ i, (r i).primes v)).surjective k
  let p : Σ i, (r i).primes v := ⟨i, P⟩
  let t := unitaryInactiveExtend J r missingRow
  have hd : inactive_slots_aux r v (Fintype.equivFin _ p) =
      Fintype.equivFin _ (inactive_primes_aux r v p) :=
    congrArg (fun x ↦ Fintype.equivFin _ (inactive_primes_aux r v x))
      ((Fintype.equivFin _).symm_apply_apply p)
  dsimp only
  rw [hd]
  rw [atPlace_apply, atPlace_apply, atPlace_apply, atPlace_apply]
  let Q := (inactive_primes_aux r v ⟨i, P⟩).2
  have ht : t i = r i := dif_pos i.property
  have hz : rowLog b (t i) v Q = rowLog b (r i) v P ∧
      rowWeight b (t i) v Q = rowWeight b (r i) v P := inactive_cast_aux b v ht P
  refine ⟨?_, hz.2⟩
  change (Pi.single (i : I) (rowLog b (t i) v Q) : I → ℝ) = _
  rw [hz.1]
  funext j
  by_cases hj : j ∈ J
  · rw [unitaryInactiveExtend, dif_pos hj, rowShift]
    by_cases he : j = i.val
    · subst j
      simp only [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne (fun h ↦ he (congrArg Subtype.val h))]
  · have he : j ≠ i.val := fun h ↦ hj (h.symm ▸ i.property)
    rw [unitaryInactiveExtend, dif_neg hj, Pi.single_eq_of_ne he]

include hn in
/-- Strict contraction is inherited even when an entire place list is empty. -/
theorem unitary_actual_inactive_strict (v : ℕ) :
    let r := unitaryInactiveRow hq he hcov χ
    ∀ k < placeCount (fun i ↦ (r i).primes) v,
      ‖atPlace (fun i ↦ rowWeight (placeNorm V) (r i)) v k‖ < 1 := by
  let a := unitaryActualEulerRow hq he hcov (fun i ↦ narrowIdealWeight (χ i))
  dsimp only [unitaryInactiveRow]
  intro k hk
  obtain ⟨j, hj⟩ := (inactive_slots_aux a v).surjective ⟨k, hk⟩
  rw [← show (inactive_slots_aux a v j).val = k from congrArg Fin.val hj,
    (inactive_slot_data_aux a (placeNorm V) v j).2]
  exact unitary_actual_euler_strict hq he hcov (fun i ↦ narrowIdealWeight (χ i))
    (fun i A ↦ (unitary_weight_norm (hn i) A).le) v j j.isLt

include hV in
omit [DecidableEq I] [Fintype I] in
/-- Keep the support convention of the actual Euler expansion, namely
prime divisors over the first `n` places with unrestricted exponents. -/
private theorem inactive_exponents_aux (n : ℕ) :
    let m := placeCount (fun i ↦ (fieldRow (K i) hcov).primes)
    let E := unitaryActualExponent hq he hV hcov
    ∃ a : (∀ v : Fin n, Fin (m v) → ℕ) ≃
        {A : ∀ i, PrimeToIdeal (q i) // UnitaryActualSupported (V := V) n A},
      ∀ k, ∀ {W : Type} [NormedAddCommGroup W] (w : ℕ → ℕ → W) (z : ℕ → ℕ → ℂ),
        (E (a k).val).sum (fun p l ↦ l • w p.1 p.2) =
          ∑ v : Fin n, ∑ i : Fin (m v), k v i • w v i ∧
        (E (a k).val).prod (fun p l ↦ z p.1 p.2 ^ l) =
          ∏ v : Fin n, ∏ i : Fin (m v), z v i ^ k v i := by
  classical
  let m := placeCount (fun i ↦ (fieldRow (K i) hcov).primes)
  let E := unitaryActualExponent hq he hV hcov
  let j : (Σ v : Fin n, Fin (m v)) ↪ (Σ v : ℕ, Fin (m v)) :=
    Function.Embedding.sigmaMap Fin.valEmbedding (fun v ↦ Function.Embedding.refl _)
  have hs (A : ∀ i, PrimeToIdeal (q i)) :
      UnitaryActualSupported (V := V) n A ↔ ↑(E A).support ⊆ Set.range j := by
    rw [unitary_actual_exponent_support hq he hV hcov]
    constructor
    · exact fun h x hx ↦ ⟨⟨⟨x.1, h x hx⟩, x.2⟩, rfl⟩
    · intro h x hx
      obtain ⟨y, rfl⟩ := h hx
      exact y.1.isLt
  let g := (E.subtypeEquiv hs).trans (Finsupp.restrictSupportEquiv (Set.range j) ℕ)
  let b : ((Σ v : Fin n, Fin (m v)) →₀ ℕ) ≃ (Set.range j →₀ ℕ) :=
    (Finsupp.domCongr j.toEquivRange).toEquiv
  let d := ((Equiv.piCurry (fun (v : Fin n) (_ : Fin (m v)) ↦ ℕ)).symm.trans
    Finsupp.equivFunOnFinite.symm).trans b
  let a := d.trans g.symm
  refine ⟨a, fun k W _ w z ↦ ?_⟩
  letI := Classical.decPred (· ∈ Set.range j)
  have ha : E (a k).val = (b (Finsupp.equivFunOnFinite.symm
      (fun x : Σ v : Fin n, Fin (m v) ↦ k x.1 x.2))).extendDomain := by
    have h := (E.subtypeEquiv hs).apply_symm_apply
      ((Finsupp.restrictSupportEquiv (Set.range j) ℕ).symm (d k))
    exact congrArg Subtype.val h
  have hb (f) : b f = f.embDomain j.toEquivRange.toEmbedding := exponent_relabel _ _
  dsimp only [E] at ha
  rw [ha, Finsupp.extendDomain_eq_embDomain_subtype, Finsupp.sum_embDomain,
    Finsupp.prod_embDomain, hb, Finsupp.sum_embDomain, Finsupp.prod_embDomain,
    Finsupp.sum_fintype, Finsupp.prod_fintype, Fintype.sum_sigma, Fintype.prod_sigma]
  · exact ⟨rfl, rfl⟩
  · simp
  · simp

private theorem inactive_slot_sums_aux (r : J → PrimeRow) (b : ℕ → ℝ) (n : ℕ)
    (k : ∀ v : Fin n, Fin (placeCount (fun i ↦ (r i).primes) v) → ℕ) :
    let t := unitaryInactiveExtend J r missingRow
    let d := fun v : Fin n ↦ inactive_slots_aux r v
    let l := fun v : Fin n ↦ k v ∘ (d v).symm
    (∑ v : Fin n, ∑ i, l v i • atPlace (rowShift b t) v i.val) =
      unitaryInactiveExtend J (∑ v : Fin n, ∑ i, k v i • atPlace (rowShift b r) v i.val) 0 ∧
    (∏ v : Fin n, ∏ i, atPlace (fun j ↦ rowWeight b (t j)) v i.val ^ l v i) =
      ∏ v : Fin n, ∏ i, atPlace (fun j ↦ rowWeight b (r j)) v i.val ^ k v i := by
  dsimp only
  let d := fun v : Fin n ↦ inactive_slots_aux r v
  constructor
  · funext j
    simp only [Finset.sum_apply]
    by_cases hj : j ∈ J
    · rw [unitaryInactiveExtend, dif_pos hj]
      simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← (d v).sum_comp]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [d, Function.comp_apply, Equiv.symm_apply_apply, Pi.smul_apply]
        rw [(inactive_slot_data_aux r b v i).1, unitaryInactiveExtend, dif_pos hj]
    · rw [unitaryInactiveExtend, dif_neg hj]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [← (d v).sum_comp]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp only [d, Pi.smul_apply]
        rw [(inactive_slot_data_aux r b v i).1, unitaryInactiveExtend, dif_neg hj, smul_zero]
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← (d v).prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp only [d, Function.comp_apply, Equiv.symm_apply_apply,
        (inactive_slot_data_aux r b v i).2]

include hV hn in
/-- On the full height space the inverse sums over exactly the active ideal
tuples with the same weights and the inactive logarithms set to zero. -/
theorem unitary_actual_inactive_euler (n : ℕ) :
    let r := unitaryInactiveRow hq he hcov χ
    HasSum (fun A : {A : ∀ i, PrimeToIdeal (q i) // UnitaryActualSupported (V := V) n A} ↦
      atomShift (unitaryInactiveExtend J (fun i ↦ Real.log (idealNorm (A.val i))) 0)
        (∏ i, narrowIdealWeight (χ i) (A.val i) / (idealNorm (A.val i) : ℂ)))
      (regularProduct (fun v ↦ localInverse (atPlace (rowShift (placeNorm V) r) v)
        (atPlace (fun i ↦ rowWeight (placeNorm V) (r i)) v)
        (placeCount (fun i ↦ (r i).primes) v)) n) := by
  let a := unitaryActualEulerRow hq he hcov (fun i ↦ narrowIdealWeight (χ i))
  let d := Equiv.piCongrRight fun v : Fin n ↦
    Equiv.arrowCongr (inactive_slots_aux a v) (Equiv.refl ℕ)
  obtain ⟨f, hf⟩ := inactive_exponents_aux hq he hV hcov n
  apply f.hasSum_iff.mp
  let r := unitaryInactiveRow hq he hcov χ
  refine (d.hasSum_iff.mpr (regularProduct_localInverse_expansion
    (atPlace (rowShift (placeNorm V) r))
    (unitary_actual_inactive_strict hq he hcov χ hn) n).2).congr_fun fun k ↦ ?_
  obtain ⟨hl, hw⟩ := unitary_actual_euler_factors hq he hV hcov
    (fun i ↦ narrowIdealWeight (χ i)) (fun i ↦ unitary_weight_multiplicative (χ i)) (f k).val
  obtain ⟨hs, hz⟩ := hf k (atPlace (rowShift (placeNorm V) a))
    (atPlace (fun i ↦ rowWeight (placeNorm V) (a i)))
  obtain ⟨hL, hW⟩ := inactive_slot_sums_aux a (placeNorm V) n k
  dsimp only [Function.comp_apply]
  change atomShift _ _ = atomShift _ _
  rw [hl, hw]
  exact congrArg₂ atomShift (hL.trans (congrArg (fun x ↦ unitaryInactiveExtend J x 0) hs.symm)).symm
    (hW.trans hz.symm).symm

variable {X : ℕ → Type} [∀ v, MeasurableSpace (X v)] {μ : ∀ v, Measure (X v)}
    [∀ v, IsFiniteMeasure (μ v)] {u : ∀ v, X v → I → ℝ} {ξ : ∀ v, X v → ℂ}
    (hu : ∀ v, Measurable (u v)) (hξ : ∀ v, Measurable (ξ v))
    (hi : ∀ v, Integrable (ξ v) (μ v))

include hV hn hu hξ hi in
/-- The finite convolution on full tuples, including the inactive atoms,
holds for arbitrary full-space kernels and centers. -/
theorem unitary_actual_inactive_convolution (n : ℕ) (G : (I → ℝ) →ᵇ ℂ) (s : I → ℝ) :
    let r := unitaryInactiveRow hq he hcov χ
    let A := fun v ↦ boxOperator (hu v) (hi v)
    let R := regularProduct (fun v ↦ A v * localTheta
      (fun k ↦ atomShift (atPlace (rowShift (placeNorm V) r) v k)
        (atPlace (fun i ↦ rowWeight (placeNorm V) (r i)) v k))
      (placeCount (fun i ↦ (r i).primes) v)) n
    let T := fun i ↦ PrimeToIdeal (q i)
    HasSum (fun x : {x : ∀ i, unitaryInactiveIndex J T i //
        UnitaryActualSupported (V := V) n (unitaryInactiveTuple T x)} ↦
      R (atomShift (fun i ↦ unitaryInactiveLog (q := q) i (x.val i))
        (∏ i, unitaryInactiveWeight (q := q) χ i (x.val i)) G) s)
      (regularProduct A n G s) := by
  intro r A R T
  have hc := regularProduct_cancel_localInverse (atPlace (rowShift (placeNorm V) r))
    (fun v ↦ hasKernel_boxOperator (hu v) (hξ v) (hi v))
    (unitary_actual_inactive_strict hq he hcov χ hn) n
  let B : (((I → ℝ) →ᵇ ℂ) →L[ℂ] ((I → ℝ) →ᵇ ℂ)) →+ ℂ :=
    { toFun := fun D ↦ D G s
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hb : Continuous B :=
    BoundedContinuousFunction.continuous_eval_const.comp
      (show Continuous (fun D : ((I → ℝ) →ᵇ ℂ) →L[ℂ] ((I → ℝ) →ᵇ ℂ) ↦ D G) from
        continuous_id.clm_apply continuous_const)
  have hs := (unitary_actual_inactive_euler hq he hV hcov χ hn n).mul_left R
  change R * _ = regularProduct A n at hc
  rw [hc] at hs
  let f := (unitaryInactiveTuple T).subtypeEquiv
    (p := fun x ↦ UnitaryActualSupported (V := V) n (unitaryInactiveTuple T x))
    (q := UnitaryActualSupported (V := V) n) (fun _ ↦ Iff.rfl)
  refine (f.hasSum_iff.mpr (hs.map B hb)).congr_fun fun x ↦ ?_
  obtain ⟨hl, hw⟩ := unitary_actual_inactive_tuple
    (fun _ A ↦ Real.log (idealNorm A))
    (fun i A ↦ narrowIdealWeight (χ i) A / (idealNorm A : ℂ)) x.val
  change R (atomShift (fun i ↦ unitaryInactiveLog (q := q) i (x.val i))
    (∏ i, unitaryInactiveWeight (q := q) χ i (x.val i)) G) s = R (atomShift _ _ G) s
  rw [unitaryInactiveLog, unitaryInactiveWeight, hl, hw]
  rfl

variable {Y : HeightOneSpectrum (𝓞 F) → Type} {phase : ∀ v, Y v → ℂ}
    {H : J → Type} [∀ i, CommGroup (H i)]
    {L : ∀ i (w : HeightOneSpectrum (𝓞 (K i))), Set (Y (unitaryBelow F w))}
    {σ : ∀ i, H i →* ℂ}

omit [DecidableEq I] [Fintype I] in
/-- At a degree-one prime, the local phase on the supplied lifts agrees
with the coefficient before division by the norm. -/
theorem unitary_actual_inactive_phase
    (hr : ∀ i, UnitaryActualResidueRay S phase (L i) (σ i) (χ i))
    (i : J) (v : ℕ) (P : (fieldRow (K i) hcov).primes v) :
    let R := primeAwayOfOver (not_dvd_primeModulus_iff (K i) hcov) ⟨v, P⟩
    let w := narrowPlace R
    (V v).asIdeal.inertiaDeg P.val = 1 →
      ∀ y ∈ L i w, phase (unitaryBelow F w) y =
        (unitaryActualEulerRow hq he hcov (fun j ↦ narrowIdealWeight (χ j)) i).phase v P := by
  intro R w hd y hy
  have hn : Ideal.absNorm w.asIdeal = Ideal.absNorm (unitaryBelow F w).asIdeal := by
    change Ideal.absNorm P.val = Ideal.absNorm (P.val.under (𝓞 F))
    rw [← P.property.2.over, relativePrime_equal_norm_iff P.property]
    exact hd
  have hQ : UnitaryNested (q i) (primeModulus (K i) S) := fun T hT hD ↦ by
    let p : HeightOneSpectrum (𝓞 (K i)) := ⟨T, Ideal.isPrime_of_prime hT, hT.ne_zero⟩
    exact (unitaryBelow_dvd F p S).mpr ((unitary_actual_support hq he i p).mp hD)
  have hU : NarrowUnramified (q i) (χ i) := unitary_nested_unramified
    (fun T hT hD ↦ by
      let p : HeightOneSpectrum (𝓞 (K i)) := ⟨T, Ideal.isPrime_of_prime hT, hT.ne_zero⟩
      exact (unitary_actual_support hq he i p).mpr ((unitaryBelow_dvd F p S).mp hD))
    (hr i).2.2.2.1
  exact (unitary_actual_idele_phase (hr i) (Finset.Subset.refl S) R hn y hy).trans
    (unitary_nested_weight hQ hU (primeToIdealOfPrime R)).symm

end Manin
