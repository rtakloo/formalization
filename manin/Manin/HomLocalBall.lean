import Manin.PlaceHaar
import Mathlib.MeasureTheory.Group.Measure

/-! Proposition 13.1, local measures. The fractional modules of the local integers at
a finite place, and their additive Haar measures. -/
namespace Manin
open IsDedekindDomain IsLocalRing MeasureTheory Multiplicative Set
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- The set of x with v(x) ≤ exp(m). For a uniformizer π this is π^(-m) O_v. -/
noncomputable def homLocalBall (m : ℤ) : AddSubgroup (v.adicCompletion K) where
  carrier := {x | Valued.v x ≤ ((ofAdd m : Multiplicative ℤ) : WithZero (Multiplicative ℤ))}
  add_mem' := fun {a b} ha hb => by
    change Valued.v (a + b) ≤ _
    exact Valuation.map_add_le _ ha hb
  zero_mem' := by
    change Valued.v (0 : v.adicCompletion K) ≤ _
    rw [map_zero]
    exact WithZero.zero_le _
  neg_mem' := fun {x} hx => by
    change Valued.v (-x) ≤ _
    rw [Valuation.map_neg]
    exact hx

/-- Membership in a fractional module is the valuation bound. -/
theorem hom_local_mem_ball {m : ℤ} {x : v.adicCompletion K} : x ∈ homLocalBall v m ↔
    Valued.v x ≤ ((ofAdd m : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := Iff.rfl

/-- The module of index zero is the ring of local integers. -/
theorem hom_local_ball_zero :
    (homLocalBall v 0 : Set (v.adicCompletion K)) = (v.adicCompletionIntegers K : Set _) := rfl

/-- There is an element of each integral valuation. -/
theorem hom_local_exists_scale (m : ℤ) : ∃ c : v.adicCompletion K,
    Valued.v c = ((ofAdd m : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
  obtain ⟨π, _, _, h⟩ := place_uniformizer_valuation v
  refine ⟨(π : v.adicCompletion K) ^ (-m), ?_⟩
  rw [map_zpow₀, h, ← WithZero.coe_zpow, ← ofAdd_zsmul]
  congr 2
  simp

/-- Multiplication by an element of valuation exp(m) shifts the index by m. -/
theorem hom_local_ball_scale {m : ℤ} {c : v.adicCompletion K}
    (hc : Valued.v c = ((ofAdd m : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    (n : ℤ) (x : v.adicCompletion K) :
    c * x ∈ homLocalBall v (m + n) ↔ x ∈ homLocalBall v n := by
  rw [hom_local_mem_ball, hom_local_mem_ball, map_mul, hc, ofAdd_add, WithZero.coe_mul]
  exact mul_le_mul_left (WithZero.zero_lt_coe _)

/-- The module of index m is π^(-m) O_v, for each element π of order one. -/
theorem hom_local_ball_fractional {π : v.adicCompletion K}
    (hπ : Valued.v π = ((ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    (m : ℤ) : (homLocalBall v m : Set (v.adicCompletion K)) =
      (fun y => π ^ (-m) * y) '' (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  have hc : Valued.v (π ^ (-m)) =
      ((ofAdd m : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    rw [map_zpow₀, hπ, ← WithZero.coe_zpow, ← ofAdd_zsmul]
    congr 2
    simp
  have h0 : π ^ (-m) ≠ 0 := (Valuation.ne_zero_iff _).mp (hc.trans_ne WithZero.coe_ne_zero)
  rw [← hom_local_ball_zero]
  ext x
  constructor
  · intro hx
    refine ⟨(π ^ (-m))⁻¹ * x, ?_, mul_inv_cancel_left₀ h0 x⟩
    refine (hom_local_ball_scale v hc 0 _).mp ?_
    rw [mul_inv_cancel_left₀ h0, add_zero]
    exact hx
  · rintro ⟨y, hy, rfl⟩
    have h := (hom_local_ball_scale v hc 0 y).mpr hy
    rwa [add_zero] at h

/-- The fractional modules are open. -/
theorem hom_local_ball_open (m : ℤ) : IsOpen (homLocalBall v m : Set (v.adicCompletion K)) := by
  refine Valued.isOpen_closedball (v.adicCompletion K) ?_
  exact WithZero.coe_ne_zero

/-- The fractional modules are compact. -/
theorem hom_local_ball_compact (m : ℤ) :
    IsCompact (homLocalBall v m : Set (v.adicCompletion K)) := by
  haveI := place_integer_compact v
  have h : IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    isCompact_iff_compactSpace.mpr (place_integer_compact v)
  obtain ⟨π, _, _, hπ⟩ := place_uniformizer_valuation v
  rw [hom_local_ball_fractional v hπ]
  exact h.image (continuous_const.mul continuous_id)

/-- An element has valuation below one exactly when its multiple of index m + 1 has index m. -/
theorem hom_local_scale_residue {m : ℤ} {c : v.adicCompletion K}
    (hc : Valued.v c = ((ofAdd (m + 1) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    (y z : v.adicCompletionIntegers K) :
    c * (y : v.adicCompletion K) - c * (z : v.adicCompletion K) ∈ homLocalBall v m ↔
      residue _ y = residue _ z := by
  have h1 : residue _ y = residue _ z ↔
      Valued.v ((y : v.adicCompletion K) - (z : v.adicCompletion K)) < 1 := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact Valuation.mem_maximalIdeal_iff (v.adicCompletion K) Valued.v (a := y - z)
  have h2 := hom_local_ball_scale v hc (-1)
    ((y : v.adicCompletion K) - (z : v.adicCompletion K))
  rw [add_neg_cancel_right] at h2
  rw [h1, ← mul_sub, h2, hom_local_mem_ball]
  generalize Valued.v ((y : v.adicCompletion K) - (z : v.adicCompletion K)) = a
  refine WithZero.cases_on a (iff_of_true (WithZero.zero_le _) zero_lt_one) fun b => ?_
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, WithZero.coe_le_coe]
  change b.toAdd ≤ -1 ↔ b.toAdd < (0 : ℤ)
  omega

variable [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]
    (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]

/-- Raising the index by one multiplies the measure by the norm of the place. -/
theorem hom_local_ball_step (m : ℤ) :
    μ.real (homLocalBall v (m + 1)) = Ideal.absNorm v.asIdeal * μ.real (homLocalBall v m) := by
  letI := placeResidueFintype v
  obtain ⟨c, hc⟩ := hom_local_exists_scale v (m + 1)
  have h0 : c ≠ 0 := (Valuation.ne_zero_iff _).mp (hc.trans_ne WithZero.coe_ne_zero)
  choose t ht using residue_surjective (R := v.adicCompletionIntegers K)
  let S : ResidueField (v.adicCompletionIntegers K) → Set (v.adicCompletion K) :=
    fun a => (fun x => x + -(c * (t a : v.adicCompletion K))) ⁻¹' (homLocalBall v m)
  have hmem (y : v.adicCompletionIntegers K) (a) :
      c * (y : v.adicCompletion K) ∈ S a ↔ residue _ y = a := by
    change _ + -_ ∈ homLocalBall v m ↔ _
    rw [← sub_eq_add_neg, hom_local_scale_residue v hc, ht]
  have hb (x : v.adicCompletion K) : x ∈ homLocalBall v (m + 1) ↔
      ∃ y : v.adicCompletionIntegers K, c * (y : v.adicCompletion K) = x := by
    have h := hom_local_ball_scale v hc 0 (c⁻¹ * x)
    rw [add_zero, mul_inv_cancel_left₀ h0] at h
    rw [h]
    constructor
    · intro hx
      exact ⟨⟨_, hx⟩, mul_inv_cancel_left₀ h0 x⟩
    · rintro ⟨y, rfl⟩
      rw [inv_mul_cancel_left₀ h0]
      exact y.property
  have hle : homLocalBall v m ≤ homLocalBall v (m + 1) := by
    intro x hx
    refine le_trans hx (WithZero.coe_le_coe.mpr ?_)
    exact ofAdd_le.mpr (by omega)
  have hS (a) (x) (hx : x ∈ S a) : ∃ y : v.adicCompletionIntegers K,
      c * (y : v.adicCompletion K) = x := by
    rw [← hb]
    have h := (homLocalBall v (m + 1)).add_mem (hle hx) ((hb _).mpr ⟨t a, rfl⟩)
    rwa [neg_add_cancel_right] at h
  have hu : (homLocalBall v (m + 1) : Set (v.adicCompletion K)) = ⋃ a, S a := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨y, rfl⟩ := (hb x).mp hx
      exact ⟨_, (hmem y _).mpr rfl⟩
    · rintro ⟨a, ha⟩
      exact (hb x).mpr (hS a x ha)
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun x ha hb' => hab ?_
    obtain ⟨y, rfl⟩ := hS a x ha
    exact ((hmem y a).mp ha).symm.trans ((hmem y b).mp hb')
  have hμ (a) : μ (S a) = μ (homLocalBall v m) := measure_preimage_add_right μ _ _
  have hM (a) : MeasurableSet (S a) :=
    ((hom_local_ball_open v m).preimage (continuous_id.add continuous_const)).measurableSet
  rw [measureReal_def, hu, measure_iUnion hd hM, tsum_fintype, Finset.sum_congr rfl
    fun a _ => hμ a, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    place_residue_card, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rfl

/-- The measure of π^(-m) O_v is N(v)^m times the measure of O_v, for every integer m. -/
theorem hom_local_ball_measure (m : ℤ) :
    μ.real (homLocalBall v m) = (Ideal.absNorm v.asIdeal : ℝ) ^ m *
      μ.real (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  have hN : (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_of_nonZeroDivisors
      ⟨_, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)
  rw [← hom_local_ball_zero]
  induction m using Int.induction_on with
  | hz => rw [zpow_zero, one_mul]
  | hp n ih => rw [hom_local_ball_step, ih, zpow_add_one₀ hN, mul_left_comm, mul_assoc,
      mul_left_comm]
  | hn n ih =>
    have h := hom_local_ball_step v μ (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    rw [zpow_sub_one₀ hN, mul_right_comm, mul_comm _ (_⁻¹), h, inv_mul_cancel_left₀ hN]

omit [BorelSpace (v.adicCompletion K)] in
/-- The measure of each fractional module is positive. -/
theorem hom_local_ball_pos (m : ℤ) : 0 < μ.real (homLocalBall v m) := by
  refine ENNReal.toReal_pos ?_ (hom_local_ball_compact v m).measure_ne_top
  exact (hom_local_ball_open v m).measure_ne_zero μ ⟨0, (homLocalBall v m).zero_mem⟩

end Manin
