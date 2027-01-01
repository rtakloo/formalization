import Manin.EntropyAuxiliaryFlattening
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! §30, pp. 115–117. Reindex the ordered leaves by positions in their
enumeration. The target is the dependent function underlying EntropyTail.
The stage integers remain external to every copy of the list. -/

namespace Manin

variable {T i n : ℕ} {W : ℕ → Type}

private theorem entropy_path_count (p : EntropyLeaf T n) :
    (entropyLeaves T n).count p = 1 := by
  rw [List.count_eq_countP, ← entropy_leaf_once p]
  apply List.countP_congr
  intro q _
  simp

private theorem entropy_paths_nodup (T n : ℕ) : (entropyLeaves T n).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro p
  exact (entropy_path_count p).le

private theorem entropy_paths_cover (p : EntropyLeaf T n) : p ∈ entropyLeaves T n :=
  List.count_pos_iff.mp (by rw [entropy_path_count]; decide)

instance entropyLeafFinite (T n : ℕ) : Fintype (EntropyLeaf T n) :=
  Fintype.ofList (entropyLeaves T n) entropy_paths_cover

/-- Use actual enumeration order, independently of the values of the blocks. -/
noncomputable def entropyPosition (T n : ℕ) :
    Fin (entropyLeaves T n).length ≃ EntropyLeaf T n :=
  Equiv.ofBijective (entropyLeaves T n).get
    ⟨List.nodup_iff_injective_get.mp (entropy_paths_nodup T n),
     fun p => List.mem_iff_get.mp (entropy_paths_cover p)⟩

abbrev EntropySlot (W : ℕ → Type) (T i n : ℕ) (k : Fin (entropyLeaves T n).length) :=
  W (entropyTarget i ((entropyLeaves T n).get k))

abbrev EntropyIndexedTail (W : ℕ → Type) (T i n : ℕ) :=
  (k : Fin (entropyLeaves T n).length) → EntropySlot W T i n k

/-- First flatten, then read the dependent data at each list position. -/
noncomputable def entropyTailEquiv (W : ℕ → Type) (T i n : ℕ) :
    EntropyNested W T i n ≃ EntropyIndexedTail W T i n :=
  let e : EntropyNested W T i n ≃ EntropyFlat W T i n :=
    ⟨entropyFlatten, entropyPack, entropy_pack_flatten, entropy_flatten_pack⟩
  e.trans (Equiv.piCongrLeft (fun p => W (entropyTarget i p)) (entropyPosition T n)).symm

theorem entropy_tail_read (x : EntropyNested W T i n) (k : Fin (entropyLeaves T n).length) :
    entropyTailEquiv W T i n x k = entropyFlatten x ((entropyLeaves T n).get k) := rfl

variable {M : Type} [CommMonoid M]

def entropyTreeMass (w : ∀ d, W d → M) (x : EntropyNested W T i n) : M :=
  (entropyNestedFactors w x).foldr (· * ·) 1

def entropySlotMass (T i n : ℕ) (w : ∀ d, W d → M)
    (k : Fin (entropyLeaves T n).length) (v : EntropySlot W T i n k) : M :=
  w (entropyTarget i ((entropyLeaves T n).get k)) v

theorem entropy_tail_product (w : ∀ d, W d → M) (x : EntropyNested W T i n) :
    entropyTreeMass w x =
      ∏ k, entropySlotMass T i n w k (entropyTailEquiv W T i n x k) := by
  let f : EntropyLeaf T n → M := fun p => w (entropyTarget i p) (entropyFlatten x p)
  calc
    entropyTreeMass w x = ((entropyLeaves T n).map f).prod := by
      unfold entropyTreeMass
      rw [← entropy_flatten_factors]
      rfl
    _ = ∏ p : EntropyLeaf T n, f p :=
      (List.prod_toFinset f (entropy_paths_nodup T n)).symm
    _ = ∏ k, entropySlotMass T i n w k (entropyTailEquiv W T i n x k) :=
      ((entropyPosition T n).prod_comp f).symm

noncomputable instance entropyNestedFinite [∀ d, Fintype (W d)] :
    Fintype (EntropyNested W T i n) :=
  Fintype.ofEquiv _ (entropyTailEquiv W T i n).symm

/-- A weighted sum for any observable on the original recursive list. -/
theorem entropy_tail_sum [∀ d, Fintype (W d)] [AddCommMonoid M]
    (w : ∀ d, W d → M) (f : EntropyNested W T i n → M) :
    (∑ x, entropyTreeMass w x * f x) =
      ∑ y : EntropyIndexedTail W T i n,
        (∏ k, entropySlotMass T i n w k (y k)) * f ((entropyTailEquiv W T i n).symm y) := by
  apply Fintype.sum_equiv (entropyTailEquiv W T i n)
  intro x
  rw [Equiv.symm_apply_apply, entropy_tail_product]

/-- Coordinates: earlier data, original plus T copies, current integer,
and n later integers. No integer lives inside a recursive list. -/
abbrev EntropyLawSpace (E A : Type) (T n : ℕ) :=
  E × (Fin (T+1) → A) × Fin T × (Fin n → Fin T)

noncomputable def entropyLawEquiv (E : Type) (W : ℕ → Type) (T i n : ℕ) :
    EntropyLawSpace E (EntropyNested W T i n) T n ≃
      EntropyLawSpace E (EntropyIndexedTail W T i n) T n :=
  Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.piCongrRight (fun _ => entropyTailEquiv W T i n))
      (Equiv.refl _))

variable {E : Type}

theorem entropy_law_integers (s : EntropyLawSpace E (EntropyNested W T i n) T n) :
    (entropyLawEquiv E W T i n s).2.2 = s.2.2 := rfl

/-- Take u = 1/T for uniform stage integers. The original and extra
copies all carry the same block weights. -/
def entropyLawMass {A : Type} (early : E → M) (mass : A → M) (u : M)
    (s : EntropyLawSpace E A T n) : M :=
  early s.1 * (∏ j, mass (s.2.1 j)) * u * (∏ _ : Fin n, u)

theorem entropy_law_product (early : E → M) (w : ∀ d, W d → M) (u : M)
    (s : EntropyLawSpace E (EntropyNested W T i n) T n) :
    entropyLawMass early (entropyTreeMass w) u s =
      entropyLawMass early (fun y => ∏ k, entropySlotMass T i n w k (y k)) u
        (entropyLawEquiv E W T i n s) := by
  unfold entropyLawMass
  simp only [entropy_tail_product]
  rfl

theorem entropy_law_sum [Fintype E] [∀ d, Fintype (W d)] [AddCommMonoid M]
    (early : E → M) (w : ∀ d, W d → M) (u : M)
    (f : EntropyLawSpace E (EntropyNested W T i n) T n → M) :
    (∑ s, entropyLawMass early (entropyTreeMass w) u s * f s) =
      ∑ z : EntropyLawSpace E (EntropyIndexedTail W T i n) T n,
        entropyLawMass early (fun y => ∏ k, entropySlotMass T i n w k (y k)) u z *
          f ((entropyLawEquiv E W T i n).symm z) := by
  apply Fintype.sum_equiv (entropyLawEquiv E W T i n)
  intro s
  rw [Equiv.symm_apply_apply, entropy_law_product]

/-- Two destinations and one copy. The nested and direct final slots
carry equal values, so the factor 3 occurs twice. -/
def entropyCollisionTree : EntropyNested (fun _ => Fin 3) 1 0 2 :=
  .step 1 (fun _ => .step 2 (fun _ => .done) .done)
    (.step 2 (fun _ => .done) .done)

example : (∏ k, entropySlotMass 1 0 2 (W := fun _ => Fin 3)
    (fun _ x => x.val + 1) k
    (entropyTailEquiv (fun _ => Fin 3) 1 0 2 entropyCollisionTree k)) = 18 := by
  rw [← entropy_tail_product]
  decide

#print axioms entropy_tail_read
#print axioms entropy_tail_product
#print axioms entropy_tail_sum
#print axioms entropy_law_integers
#print axioms entropy_law_product
#print axioms entropy_law_sum

end Manin
