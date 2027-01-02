import Manin.UnitaryWholeBlockStep
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Provisional A180. arXiv:2612.37749v1, §28, lines 6535–6549, 6591–6604
and 6616–6623. The selected slot can be removed from the original product
law on every test. The residual record contains the unaltered later draw.
The placeholder at the omitted slot has mass one and carries no weight from
the removed draw. The frame rule and geometric component cover remain inputs. -/

namespace Manin

open Finset
open scoped Classical

variable {W I P X : Type}

private theorem coset_disjoint (S : UnitaryWholePoleSlot P) :
    (S.primes : Set ℕ).PairwiseDisjoint (fun p ↦ (S.cosets p).image (Prod.mk p)) := by
  intro p _ q _ hpq
  change Disjoint ((S.cosets p).image (Prod.mk p)) ((S.cosets q).image (Prod.mk q))
  rw [disjoint_left]
  intro y hy hz
  obtain ⟨x, _, rfl⟩ := mem_image.mp hy
  obtain ⟨t, _, ht⟩ := mem_image.mp hz
  exact hpq (congrArg Prod.fst ht.symm)

/-- The prime and its coset are a single draw. The full finite support includes
every coset in the given conditional law, regardless of the witness event. -/
noncomputable def unitaryWholePrimeCosetLaw (S : UnitaryWholePoleSlot P) :
    UnitaryWholeTranslateLaw (ℕ × P) where
  records := S.primes.biUnion fun p ↦ (S.cosets p).image (Prod.mk p)
  weight := fun y ↦ S.weight y.1 * S.contact y.1 y.2
  nonneg := by
    intro y hy
    obtain ⟨p, hp, hy⟩ := mem_biUnion.mp hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact mul_nonneg (S.weight_nonneg p hp) (S.contact_nonneg p hp x hx)
  total := by
    rw [sum_biUnion (coset_disjoint S)]
    calc
      _ = ∑ p ∈ S.primes, S.weight p := by
        refine sum_congr rfl fun p hp ↦ ?_
        rw [sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)]
        simp only [← mul_sum, S.contact_sum p hp, mul_one]
      _ = 1 := S.weight_sum

/-- The full prime and coset law evaluates every test in the order used by
the class estimates. -/
theorem unitary_whole_prime_coset_law (S : UnitaryWholePoleSlot P) :
    UnitaryWholePoleSameLaw (unitaryWholePrimeCosetLaw S) S := by
  intro f
  dsimp only [unitaryWholePrimeCosetLaw]
  rw [sum_biUnion (coset_disjoint S)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h), mul_sum]
  exact sum_congr rfl fun x _ ↦ mul_assoc _ _ _

/-- The local order, minimum, exceptional integer and witness may depend on
the residual data. Agreement of the prime and coset fields on the original
support suffices for the full law required by the class model. -/
theorem unitary_whole_prime_coset_test (S T : UnitaryWholePoleSlot P)
    (hprimes : S.primes = T.primes)
    (hweight : ∀ p ∈ S.primes, S.weight p = T.weight p)
    (hcosets : ∀ p ∈ S.primes, S.cosets p = T.cosets p)
    (hcontact : ∀ p ∈ S.primes, ∀ x ∈ S.cosets p, S.contact p x = T.contact p x) :
    UnitaryWholePoleSameLaw (unitaryWholePrimeCosetLaw S) T := by
  intro f
  rw [unitary_whole_prime_coset_law S f, ← hprimes]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [hweight p hp, ← hcosets p hp]
  apply congrArg (T.weight p * ·)
  exact sum_congr rfl fun x hx ↦ by rw [hcontact p hp x hx]

/-- Product of the other slots with the untouched tail law. -/
noncomputable def unitaryWholeProductLaw (a : UnitaryWholeTranslateLaw P)
    (b : UnitaryWholeTranslateLaw W) : UnitaryWholeTranslateLaw (P × W) where
  records := a.records ×ˢ b.records
  weight := fun z ↦ a.weight z.1 * b.weight z.2
  nonneg := fun z hz ↦ mul_nonneg (a.nonneg _ (mem_product.mp hz).1)
    (b.nonneg _ (mem_product.mp hz).2)
  total := by
    rw [sum_product]
    simp only [← mul_sum, b.total, mul_one, a.total]

variable [Fintype I] [DecidableEq I]

/-- One layer of slots with their original weights. -/
noncomputable def unitaryWholeLayerLaw (a : I → UnitaryWholeTranslateLaw P) :
    UnitaryWholeTranslateLaw (I → P) where
  records := Fintype.piFinset fun i ↦ (a i).records
  weight := fun e ↦ ∏ i, (a i).weight (e i)
  nonneg := fun e he ↦ prod_nonneg fun i _ ↦ (a i).nonneg _ (Fintype.mem_piFinset.mp he i)
  total := by
    rw [← prod_univ_sum (fun i ↦ (a i).records) (fun i ↦ (a i).weight)]
    exact prod_eq_one fun i _ ↦ (a i).total

/-- Omit the slot by replacing its law with a single point of weight one.
The placeholder is fixed before the draw and is overwritten on reinsertion. -/
noncomputable def unitaryWholeOmittedLayer (a : I → UnitaryWholeTranslateLaw P)
    (i : I) (v : P) : UnitaryWholeTranslateLaw (I → P) :=
  unitaryWholeLayerLaw (Function.update a i
    { records := {v}, weight := fun _ ↦ 1
      nonneg := fun _ _ ↦ zero_le_one, total := by simp })

private theorem omitted_mem (a : I → UnitaryWholeTranslateLaw P) (i : I) (v : P)
    (e : I → P) :
    e ∈ (unitaryWholeOmittedLayer a i v).records ↔
      e i = v ∧ ∀ j, j ≠ i → e j ∈ (a j).records := by
  rw [unitaryWholeOmittedLayer, unitaryWholeLayerLaw, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨by simpa using h i, fun j hj ↦ by simpa [hj] using h j⟩
  · rintro ⟨hi, h⟩ j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simpa [hj] using h j hj

/-- Reindex the original layer by the residual tuple and the removed draw.
The residual weight is the product over exactly the remaining indices. -/
theorem unitary_whole_layer_split (a : I → UnitaryWholeTranslateLaw P) (i : I) (v : P)
    (f : (I → P) → P → ℝ) :
    (∑ e ∈ (unitaryWholeLayerLaw a).records, (unitaryWholeLayerLaw a).weight e *
      f (Function.update e i v) (e i)) =
    ∑ z ∈ (unitaryWholeOmittedLayer a i v).records, (unitaryWholeOmittedLayer a i v).weight z *
      ∑ y ∈ (a i).records, (a i).weight y * f z y := by
  simp_rw [mul_sum]
  rw [← sum_product' _ _ (fun z y ↦
    (unitaryWholeOmittedLayer a i v).weight z * ((a i).weight y * f z y))]
  refine sum_nbij' (fun e ↦ (Function.update e i v, e i))
    (fun z ↦ Function.update z.1 i z.2) ?_ ?_ ?_ ?_ ?_
  · intro e he
    have h := Fintype.mem_piFinset.mp he
    exact mem_product.mpr ⟨(omitted_mem a i v _).mpr
      ⟨by simp, fun j hj ↦ by simpa [hj] using h j⟩, h i⟩
  · intro z hz
    obtain ⟨h, hy⟩ := mem_product.mp hz
    obtain ⟨_, hz'⟩ := (omitted_mem a i v _).mp h
    apply Fintype.mem_piFinset.mpr
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hy
    · simpa [hj] using hz' j hj
  · intro e _
    ext j
    by_cases hj : j = i <;> simp [hj]
  · intro z hz
    have hi := ((omitted_mem a i v _).mp (mem_product.mp hz).1).1
    apply Prod.ext
    · funext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simp [hj]
    · simp
  · intro e _
    have hw : (unitaryWholeOmittedLayer a i v).weight (Function.update e i v) =
        ∏ j ∈ univ.erase i, (a j).weight (e j) := by
      dsimp only [unitaryWholeOmittedLayer, unitaryWholeLayerLaw]
      rw [← prod_erase_mul univ _ (mem_univ i), Function.update_self]
      change _ * (1 : ℝ) = _
      rw [mul_one]
      refine prod_congr rfl fun j hj ↦ ?_
      simp [(mem_erase.mp hj).1]
    dsimp only
    change (∏ j, (a j).weight (e j)) * _ = _
    rw [hw, ← mul_assoc, prod_erase_mul univ (fun j ↦ (a j).weight (e j)) (mem_univ i)]

/-- The retained record contains the other draws and the original later
record. Only the selected draw is passed to the conditional law. -/
def unitaryWholeSlotSplit (decode : W → (I → P) × W) (i : I) (v : P)
    (w : W) : ((I → P) × W) × P :=
  ((Function.update (decode w).1 i v, (decode w).2), (decode w).1 i)

/-- The layer product and the original tail factorization imply the
removed-slot factorization for every test, without conditioning on regularity. -/
theorem unitary_whole_slot_factorization (b : UnitaryWholeBlockData W I (ℕ × P) X)
    (l : ℕ) (hl : l < b.layers) (a : I → UnitaryWholeTranslateLaw (ℕ × P))
    (hLayer : b.layer l = unitaryWholeLayerLaw a)
    (decode : W → (I → ℕ × P) × W)
    (hdecode : ∀ e ∈ (b.layer l).records, ∀ w ∈ (b.tail (l + 1)).records,
      decode (b.join l e w) = (e, w)) (i : I) (v : ℕ × P) :
    UnitaryWholePoleFactorization (b.tail l)
      (unitaryWholeProductLaw (unitaryWholeOmittedLayer a i v) (b.tail (l + 1)))
      (fun _ ↦ a i) (unitaryWholeSlotSplit decode i v) := by
  intro f
  rw [b.product l hl]
  let g := fun z y ↦ ∑ w ∈ (b.tail (l + 1)).records,
    (b.tail (l + 1)).weight w * f (z, w) y
  calc
    _ = ∑ e ∈ (unitaryWholeLayerLaw a).records, (unitaryWholeLayerLaw a).weight e *
        g (Function.update e i v) (e i) := by
      rw [← hLayer]
      refine sum_congr rfl fun e he ↦ ?_
      apply congrArg ((b.layer l).weight e * ·)
      refine sum_congr rfl fun w hw ↦ ?_
      rw [unitaryWholeSlotSplit, hdecode e he w hw]
    _ = _ := by
      rw [unitary_whole_layer_split]
      dsimp only [unitaryWholeProductLaw]
      rw [sum_product]
      refine sum_congr rfl fun z _ ↦ ?_
      unfold g
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w _ ↦ ?_
      refine sum_congr rfl fun y _ ↦ ?_
      ac_rfl

variable {G : Type} [Group G] {K : Subgroup G}

/-- Build the slot of the whole-block step using the same residual record type
for all selected labels. The geometric rule can inspect the other draws and
the later record, but its argument contains no selected draw. -/
noncomputable def unitaryWholeProductSlot (b : UnitaryWholeBlockData W I (ℕ × P) G)
    (l : ℕ) (a : I → UnitaryWholeTranslateLaw (ℕ × P))
    (decode : W → (I → ℕ × P) × W) (i : I) (v : ℕ × P)
    (frame : ((I → ℕ × P) × W) → G) (list : Finset K)
    (components : Finset (Set G)) (scale : ℝ) :
    UnitaryWholeBlockSlot W P ((I → ℕ × P) × W) K where
  residual := unitaryWholeProductLaw (unitaryWholeOmittedLayer a i v) (b.tail (l + 1))
  slot := fun _ ↦ a i
  split := unitaryWholeSlotSplit decode i v
  frame := frame
  list := list
  components := components
  scale := scale

/-- Supply the label model's law for each permitted insertion. The local test
may vary with the residual record and insertion, but its prime and coset
weights agree with the selected slot on the original support. -/
theorem unitary_whole_product_slot_law (b : UnitaryWholeBlockData W I (ℕ × P) G)
    (l : ℕ) (a : I → UnitaryWholeTranslateLaw (ℕ × P))
    (decode : W → (I → ℕ × P) × W) (i : I) (v : ℕ × P)
    (frame : ((I → ℕ × P) × W) → G) (list : Finset K)
    (components : Finset (Set G)) (scale : ℝ) (past : ℕ → I → Option (ℕ × P))
    (V : Set G) (S : UnitaryWholePoleSlot P)
    (test : ((I → ℕ × P) × W) → K → UnitaryWholePoleSlot P)
    (hslot : a i = unitaryWholePrimeCosetLaw S)
    (hdata : let s := unitaryWholeProductSlot b l a decode i v frame list components scale
      ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
      let T := test z h₀
      S.primes = T.primes ∧
      (∀ p ∈ S.primes, S.weight p = T.weight p) ∧
      (∀ p ∈ S.primes, S.cosets p = T.cosets p) ∧
      ∀ p ∈ S.primes, ∀ x ∈ S.cosets p, S.contact p x = T.contact p x) :
    let s := unitaryWholeProductSlot b l a decode i v frame list components scale
    ∀ z ∈ s.residual.records, ∀ h₀, s.insertion b l past V z h₀ →
      UnitaryWholePoleSameLaw (s.slot z) (test z h₀) := by
  intro s z hz h₀ hh
  obtain ⟨hp, hw, hc, ht⟩ := hdata z hz h₀ hh
  change UnitaryWholePoleSameLaw (a i) (test z h₀)
  rw [hslot]
  exact unitary_whole_prime_coset_test S (test z h₀) hp hw hc ht

/-- The original layer law supplies both the product and draw fields of the
geometric interface. The residual frame, insertion list and child cover are
the remaining inputs. -/
theorem unitary_whole_product_slot_geometry (b : UnitaryWholeBlockData W I (ℕ × P) G)
    (l : ℕ) (hl : l < b.layers) (a : I → UnitaryWholeTranslateLaw (ℕ × P))
    (hLayer : b.layer l = unitaryWholeLayerLaw a)
    (decode : W → (I → ℕ × P) × W)
    (hdecode : ∀ e ∈ (b.layer l).records, ∀ w ∈ (b.tail (l + 1)).records,
      decode (b.join l e w) = (e, w)) (i : I) (v : ℕ × P)
    (frame : ((I → ℕ × P) × W) → G) (list : Finset K)
    (components : Finset (Set G)) (scale : ℝ) (past : ℕ → I → Option (ℕ × P))
    (V : Set G) (irreducible : Set G → Prop) (dim degree : Set G → ℕ) (A D : ℕ)
    (hframe : ∀ e ∈ (b.layer l).records, ∀ w ∈ (b.tail (l + 1)).records,
      b.regular l past (b.join l e w) → ∀ y ∈ b.frames l past (b.join l e w),
      let r := frame (Function.update e i v, w)
      let p := unitaryWholeBlockPast past l e i
      b.regular (l + 1) p w ∧ r ∈ b.frames (l + 1) p w ∧ ∃ h : K, y = r * h)
    (hlisted : ∀ z h,
      (unitaryWholeProductSlot b l a decode i v frame list components scale).insertion
        b l past V z h → h ∈ list)
    (hcover : UnitaryWholeTranslateCover b.relative V list components irreducible dim degree
      (b.cap l) A D) :
    (unitaryWholeProductSlot b l a decode i v frame list components scale).Geometry
      b l past V i irreducible dim degree A D := by
  refine ⟨unitary_whole_slot_factorization b l hl a hLayer decode hdecode i v,
    ?_, ?_, hlisted, hcover⟩
  · intro e he w hw
    simp only [unitaryWholeProductSlot, unitaryWholeSlotSplit, hdecode e he w hw]
  · intro e he w hw hr y hy
    simpa only [unitaryWholeProductSlot, unitaryWholeSlotSplit, hdecode e he w hw] using
      hframe e he w hw hr y hy

end Manin
