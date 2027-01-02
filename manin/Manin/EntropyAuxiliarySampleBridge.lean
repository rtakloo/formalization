import Manin.EntropyAuxiliarySample
import Manin.EntropyAuxiliaryLawTransport
import Manin.EntropyAuxiliaryNormalization

/-! The sample's internal index counts tagged leaves. Only the external
integer tuple is indexed by the number of later stages. -/

namespace Manin

variable {E : Type} {W : ℕ → Type} {T i n : ℕ}

def entropySampleBridge (E : Type) (W : ℕ → Type) (T i n : ℕ) :
    EntropyLawSpace E (EntropyIndexedTail W T i n) T n ≃
      EntropyAuxiliarySample E (EntropySlot W T i n) T × (Fin n → Fin T) where
  toFun x := (⟨x.1, x.2.1, x.2.2.1⟩, x.2.2.2)
  invFun y := (y.1.earlier, y.1.tails, y.1.stage, y.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem entropy_sample_coordinates
    (s : EntropyLawSpace E (EntropyIndexedTail W T i n) T n) :
    let y := entropySampleBridge E W T i n s
    y.1.earlier = s.1 ∧ y.1.tails 0 = s.2.1 0 ∧
      (∀ a : Fin T, y.1.tails a.succ = s.2.1 a.succ) ∧
      y.1.stage = s.2.2.1 ∧ (∀ k : Fin n, y.2 k = s.2.2.2 k) :=
  ⟨rfl, rfl, fun _ => rfl, rfl, fun _ => rfl⟩

theorem entropy_sample_inverse
    (y : EntropyAuxiliarySample E (EntropySlot W T i n) T × (Fin n → Fin T)) :
    (entropySampleBridge E W T i n).symm y =
      (y.1.earlier, y.1.tails, y.1.stage, y.2) := rfl

variable (early : E → ℝ) (w : ∀ d, W d → ℝ)

theorem entropy_sample_mass (s : EntropyLawSpace E (EntropyIndexedTail W T i n) T n) :
    entropyLawMass early (fun y => ∏ k, entropySlotMass T i n w k (y k)) (1 / T : ℝ) s =
      entropyAuxiliaryWeight early (entropySlotMass T i n w)
        (entropySampleBridge E W T i n s).1 * (1 / T : ℝ) ^ n := by
  simp only [entropyLawMass, entropyAuxiliaryWeight, div_eq_mul_inv, one_mul,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

theorem entropy_sample_nonneg (he : ∀ e, 0 ≤ early e) (hw : ∀ d x, 0 ≤ w d x)
    (s : EntropyLawSpace E (EntropyIndexedTail W T i n) T n) :
    0 ≤ entropyLawMass early (fun y => ∏ k, entropySlotMass T i n w k (y k))
      (1 / T : ℝ) s := by
  rw [entropy_sample_mass]
  unfold entropyAuxiliaryWeight
  exact mul_nonneg (div_nonneg (mul_nonneg (he _)
    (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hw _ _))
    (Nat.cast_nonneg _)) (pow_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) _)

variable [Fintype E] [∀ d, Fintype (W d)]

theorem entropy_sample_sum (f : EntropyLawSpace E (EntropyIndexedTail W T i n) T n → ℝ) :
    (∑ s, entropyLawMass early (fun y => ∏ k, entropySlotMass T i n w k (y k))
        (1 / T : ℝ) s * f s) =
      ∑ y : EntropyAuxiliarySample E (EntropySlot W T i n) T × (Fin n → Fin T),
        entropyAuxiliaryWeight early (entropySlotMass T i n w) y.1 * (1 / T : ℝ) ^ n *
          f ((entropySampleBridge E W T i n).symm y) := by
  apply Fintype.sum_equiv (entropySampleBridge E W T i n)
  intro s
  rw [Equiv.symm_apply_apply, entropy_sample_mass]

theorem entropy_nested_sample_sum (f : EntropyLawSpace E (EntropyNested W T i n) T n → ℝ) :
    (∑ s, entropyLawMass early (entropyTreeMass w) (1 / T : ℝ) s * f s) =
      ∑ y : EntropyAuxiliarySample E (EntropySlot W T i n) T × (Fin n → Fin T),
        entropyAuxiliaryWeight early (entropySlotMass T i n w) y.1 * (1 / T : ℝ) ^ n *
          f ((entropyLawEquiv E W T i n).symm ((entropySampleBridge E W T i n).symm y)) := by
  rw [entropy_law_sum]
  exact entropy_sample_sum early w (fun z => f ((entropyLawEquiv E W T i n).symm z))

theorem entropy_sample_normalized (hT : 0 < T) (he : ∑ e, early e = 1)
    (hb : ∀ k, ∑ x, entropySlotMass T i n w k x = 1) :
    (∑ s : EntropyLawSpace E (EntropyIndexedTail W T i n) T n,
      entropyLawMass early (fun y => ∏ k, entropySlotMass T i n w k (y k))
        (1 / T : ℝ) s) = 1 := by
  have hu : (∑ _r : Fin n → Fin T, (1 / T : ℝ) ^ n) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← mul_pow]
    simp [hT.ne']
  have hs := entropy_sample_sum (T := T) (i := i) (n := n) early w (fun _ => 1)
  simp only [mul_one] at hs
  rw [hs, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, hu, mul_one]
  exact entropy_auxiliary_weight_sum early (entropySlotMass T i n w) hT he hb

/-- Both outer tails contain two distinct paths carrying the same final
value 2. Each contributes the weight 3 twice, giving (2 * 3 * 3)^2. -/
theorem entropy_sample_collision :
    let z : EntropyLawSpace Unit (EntropyNested (fun _ => Fin 3) 1 0 2) 1 2 :=
      ((), fun _ => entropyCollisionTree, 0, fun _ => 0)
    let y := entropySampleBridge Unit (fun _ => Fin 3) 1 0 2
      (entropyLawEquiv Unit (fun _ => Fin 3) 1 0 2 z)
    entropyAuxiliaryWeight (fun _ => 1)
      (entropySlotMass 1 0 2 (W := fun _ => Fin 3) (fun _ x => (x.val : ℝ) + 1))
      y.1 * (1 / 1 : ℝ) ^ 2 = 324 := by
  dsimp only
  have h := entropy_law_product (fun _ : Unit => (1 : ℝ))
    (W := fun _ => Fin 3) (fun _ x => (x.val : ℝ) + 1) (1 / (↑(1 : ℕ) : ℝ))
    (T := 1) (i := 0) (n := 2) ((), fun _ => entropyCollisionTree, 0, fun _ => 0)
  rw [entropy_sample_mass] at h
  simp only [Nat.cast_one] at h
  rw [← h]
  norm_num [entropyLawMass, entropyTreeMass,
    entropyNestedFactors, entropyCollisionTree, List.finRange_succ]

#print axioms entropySampleBridge
#print axioms entropy_sample_coordinates
#print axioms entropy_sample_inverse
#print axioms entropy_sample_mass
#print axioms entropy_sample_nonneg
#print axioms entropy_sample_sum
#print axioms entropy_nested_sample_sum
#print axioms entropy_sample_normalized
#print axioms entropy_sample_collision

end Manin
