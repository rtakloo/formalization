import Manin.NormWindows
import Manin.RationalIdeals
import Manin.NumberFieldIdeals

/-! §3, Lemma 3.3, Step 1. In degree one the absolute norm is a
coordinate on integral ideals and carries coprime norm windows to the
corresponding positive integers. -/

namespace Manin

open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 1)

include hK

theorem degreeOne_absNorm_span (n : ℕ) :
    Ideal.absNorm (Ideal.span ({(n : 𝓞 K)} : Set (𝓞 K))) = n := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 K)) n,
    Algebra.norm_algebraMap_of_basis (NumberField.RingOfIntegers.basis K) (n : ℤ),
    ← Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis K),
    NumberField.RingOfIntegers.rank, hK, pow_one, Int.natAbs_natCast]

/-- The norm generator belongs to I, and its principal ideal has the
same norm. Multiplicativity then forces the quotient ideal to be a unit. -/
theorem degreeOne_span_absNorm (I : Ideal (𝓞 K)) :
    Ideal.span ({(Ideal.absNorm I : 𝓞 K)} : Set (𝓞 K)) = I := by
  by_cases h : I = ⊥
  · simp [h]
  obtain ⟨J, he⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_singleton_absNorm_le I)
  have hm := congrArg Ideal.absNorm he
  rw [degreeOne_absNorm_span hK, map_mul] at hm
  have hJ : Ideal.absNorm J = 1 := Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h)) (hm.symm.trans (mul_one _).symm)
  rw [he, Ideal.absNorm_eq_one_iff.mp hJ, ← Ideal.one_eq_top, mul_one]

theorem degreeOne_natCast_mem_iff (I : Ideal (𝓞 K)) (n : ℕ) :
    (n : 𝓞 K) ∈ I ↔ Ideal.absNorm I ∣ n := by
  constructor
  · intro hn
    have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem I).mpr hn)
    rwa [degreeOne_absNorm_span hK] at h
  · intro hn
    rw [← degreeOne_span_absNorm hK I, Ideal.mem_span_singleton]
    exact Nat.cast_dvd_cast hn

theorem degreeOne_isCoprime_iff (I J : Ideal (𝓞 K)) :
    IsCoprime I J ↔ (Ideal.absNorm I).Coprime (Ideal.absNorm J) := by
  rw [Ideal.isCoprime_iff_sup_eq, Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro h
    let d := Nat.gcd (Ideal.absNorm I) (Ideal.absNorm J)
    have hle (L : Ideal (𝓞 K)) (hd : d ∣ Ideal.absNorm L) :
        L ≤ Ideal.span ({(d : 𝓞 K)} : Set (𝓞 K)) := by
      rw [← degreeOne_span_absNorm hK L, Ideal.span_singleton_le_iff_mem,
        Ideal.mem_span_singleton]
      exact Nat.cast_dvd_cast hd
    have ht := sup_le (hle I (Nat.gcd_dvd_left _ _)) (hle J (Nat.gcd_dvd_right _ _))
    rw [h, top_le_iff] at ht
    exact (degreeOne_absNorm_span hK d).symm.trans (Ideal.absNorm_eq_one_iff.mpr ht)
  · intro h
    apply Ideal.absNorm_eq_one_iff.mp
    apply Nat.eq_one_of_dvd_one
    rw [← h]
    exact Nat.dvd_gcd (Ideal.absNorm_dvd_absNorm_of_le le_sup_left)
      (Ideal.absNorm_dvd_absNorm_of_le le_sup_right)

noncomputable def degreeOneIdealEquiv (q : (Ideal (𝓞 K))⁰) :
    PrimeToIdeal q ≃ {n : ℕ // 1 ≤ n ∧ n.Coprime (Ideal.absNorm q.val)} where
  toFun I := ⟨Ideal.absNorm I.val,
    Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp I.property.1),
    (degreeOne_isCoprime_iff hK I.val q.val).mp I.property.2⟩
  invFun n := ⟨Ideal.span {(n.val : 𝓞 K)},
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp n.property.1)),
    (degreeOne_isCoprime_iff hK _ _).mpr (by rw [degreeOne_absNorm_span hK]; exact n.property.2)⟩
  left_inv I := Subtype.ext (degreeOne_span_absNorm hK I.val)
  right_inv n := Subtype.ext (degreeOne_absNorm_span hK n.val)

theorem degreeOneIdealEquiv_val (q : (Ideal (𝓞 K))⁰) (I : PrimeToIdeal q) :
    (degreeOneIdealEquiv hK q I).val = Ideal.absNorm I.val := rfl

theorem degreeOne_mem_window_iff (q : (Ideal (𝓞 K))⁰) (X : ℝ) (I : PrimeToIdeal q) :
    I ∈ normWindow q X ↔
      degreeOneIdealEquiv hK q I ∈ coprimeWindow (Ideal.absNorm q.val) X := by
  rw [mem_normWindow, mem_coprimeWindow, degreeOneIdealEquiv_val, idealNorm]

/-- The characteristic of the quotient by q is precisely the norm of q. -/
noncomputable def degreeOneQuotientEquiv (q : (Ideal (𝓞 K))⁰) :
    ZMod (Ideal.absNorm q.val) ≃+* (𝓞 K ⧸ q.val) := by
  letI : CharP (𝓞 K ⧸ q.val) (Ideal.absNorm q.val) := ⟨fun n => by
    rw [← map_natCast (Ideal.Quotient.mk q.val) n, Ideal.Quotient.eq_zero_iff_mem,
      degreeOne_natCast_mem_iff hK]⟩
  letI := q.val.finiteQuotientOfFreeOfNeBot (nonZeroDivisors.ne_zero q.property)
  letI := Fintype.ofFinite (𝓞 K ⧸ q.val)
  exact ZMod.ringEquiv _ (by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Nat.card_eq_fintype_card])

theorem degreeOne_rayResidue (q : (Ideal (𝓞 K))⁰) :
    rayResidue q 1 = ∏ p ∈ (Ideal.absNorm q.val).primeFactors, (1 - (p : ℝ)⁻¹) := by
  haveI : NeZero (Ideal.absNorm q.val) := ⟨Ideal.absNorm_ne_zero_of_nonZeroDivisors q⟩
  let e := Units.mapEquiv (degreeOneQuotientEquiv hK q).toMulEquiv
  rw [rayResidue, one_mul, ← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, rational_residue]

theorem degreeOne_rayClassCount (q : (Ideal (𝓞 K))⁰) [NeZero (Ideal.absNorm q.val)] :
    RayClassCount (normWindow q) (coprimeClass (Ideal.absNorm q.val) ∘ degreeOneIdealEquiv hK q)
      (rayResidue q 1) := by
  rw [degreeOne_rayResidue hK]
  intro j
  apply (rayClassCount_coprime (Ideal.absNorm q.val) j).congr'
  refine Filter.Eventually.of_forall fun X => ?_
  dsimp only
  congr 2
  symm
  apply Finset.card_bij (fun I _ => degreeOneIdealEquiv hK q I)
  · intro I hI
    obtain ⟨h, hh⟩ := Finset.mem_filter.mp hI
    exact Finset.mem_filter.mpr ⟨(degreeOne_mem_window_iff hK q X I).mp h, hh⟩
  · exact fun _ _ _ _ h => (degreeOneIdealEquiv hK q).injective h
  · intro n hn
    obtain ⟨I, rfl⟩ := (degreeOneIdealEquiv hK q).surjective n
    obtain ⟨h, hh⟩ := Finset.mem_filter.mp hn
    exact ⟨I, Finset.mem_filter.mpr ⟨(degreeOne_mem_window_iff hK q X I).mpr h, hh⟩, rfl⟩

open Filter Topology in
theorem tendsto_degreeOne_count (q : (Ideal (𝓞 K))⁰) :
    Tendsto (fun X : ℝ => ((normWindow q X).card : ℝ) / X) atTop (𝓝 (rayResidue q 1)) := by
  haveI : NeZero (Ideal.absNorm q.val) := ⟨Ideal.absNorm_ne_zero_of_nonZeroDivisors q⟩
  exact tendsto_ray_class_count (degreeOne_rayClassCount hK q)

end Manin
