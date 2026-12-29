import HilbertTTNarrowShift
import HilbertTTStrataUniform

/-! §27, v1 lines 6135–6155. Work within one chosen representative.
The sharp norm cutoff and the dual coefficient are attached to the
generator z+y. The dual phase is taken before splitting into boxes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField FractionalIdeal Finset
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
local notation "R" => 𝓞 F
local notation "D" => (Ideal (𝓞 F))⁰
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
set_option maxHeartbeats 1400000

theorem tt_generator_norm (c : Ideal R) (hc : c ≠ 0) (I : D) (x : F)
    (hg : spanSingleton R⁰ x = (↑(c * I.val) : J)) (w : FinitePlace F)
    (hcop : ¬ w.maximalIdeal.asIdeal ∣ I.val) :
    ‖ttEmb w x‖ = (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)^(-(localExponent c w:ℝ)) := by
  have hi := nonZeroDivisors.coe_ne_zero I
  have hx : x ≠ 0 := by
    apply (spanSingleton_ne_zero_iff (S:=R⁰)).mp
    rw [hg]
    exact coeIdeal_ne_zero.mpr (mul_ne_zero hc hi)
  have hz : localExponent I.val w = 0 := by
    by_contra h
    exact hcop ((Associates.count_ne_zero_iff_dvd hi w.maximalIdeal.irreducible).mp h)
  apply (tt_norm_val w _ _).mpr
  rw [ttEmb,tt_principal_val w x hx,hg,coeIdeal_mul,
    count_mul F _ (coeIdeal_ne_zero.mpr hc) (coeIdeal_ne_zero.mpr hi),
    count_coe F _ hc,count_coe F _ hi]
  change ttVal ((localExponent c w:ℤ) + (localExponent I.val w:ℤ)) = _
  rw [hz,Int.natCast_zero,add_zero]

variable (C : (Ideal (𝓞 F))⁰ → Ideal (𝓞 F)) (α : (Ideal (𝓞 F))⁰ → F) (c : Ideal (𝓞 F))
variable (E : Finset (FinitePlace F)) (T X : ℝ)

def ttInBlock (I : D) : Prop :=
  C I = c ∧ T ≤ (Ideal.absNorm I.val:ℝ) ∧ (Ideal.absNorm I.val:ℝ) < 2*T ∧
    (Ideal.absNorm I.val:ℝ) ≤ X ∧ ∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ I.val

theorem tt_generator_inj (hc : c ≠ 0)
    (hg : ∀ I : D, spanSingleton R⁰ (α I) = (↑(C I * I.val) : J))
    {I L : D} (hi : C I = c) (hl : C L = c) (he : α I = α L) : I = L := by
  have hm : (↑(c * I.val) : J) = (↑(c * L.val) : J) := by
    simpa only [hg,hi,hl] using congrArg (spanSingleton R⁰) he
  apply Subtype.ext
  exact mul_left_cancel₀ hc ((coeIdeal_inj (K:=F)).mp hm)

def ttDualWeight (I : D) (u : ℂ) : ℂ :=
  ((T / (Ideal.absNorm I.val:ℝ) : ℝ) : ℂ) * ((‖u‖:ℂ)/u)

theorem tt_dual_weight (I : D) (u : ℂ) (ht : 1 ≤ T) (hi : T ≤ (Ideal.absNorm I.val:ℝ)) :
    ‖ttDualWeight T I u‖ ≤ 1 ∧
    ttDualWeight T I u * u = ((T * (‖u‖ / (Ideal.absNorm I.val:ℝ)) : ℝ) : ℂ) := by
  by_cases h : u = 0
  · simp [ttDualWeight,h]
  have ht0 := zero_lt_one.trans_le ht
  have hi0 := ht0.trans_le hi
  constructor
  · rw [ttDualWeight,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (div_pos ht0 hi0),Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h),mul_one]
    exact (div_le_one hi0).mpr hi
  · rw [ttDualWeight,mul_assoc,div_mul_cancel₀ _ h,← Complex.ofReal_mul]
    congr 1
    ring

theorem tt_shift_product (hc : c ≠ 0) (ht : 1 ≤ T)
    (hg : ∀ I : D, spanSingleton R⁰ (α I) = (↑(C I * I.val) : J))
    (U : D → ℂ) :
    ∃ A : F → ℂ, (∀ x, ‖A x‖ ≤ 1) ∧
      (∀ x, A x ≠ 0 → (∃ I, ttInBlock C c E T X I ∧ α I = x) ∧
        ∀ w : E, ‖ttEmb w.val x‖ =
          (Ideal.absNorm w.val.maximalIdeal.asIdeal:ℝ)^(-(localExponent c w.val:ℝ))) ∧
      (∀ I, ttInBlock C c E T X I → A (α I) = ttDualWeight T I (U I)) ∧
      ∀ s : Finset D, (∀ I ∈ s, ttInBlock C c E T X I) →
        (∑ I ∈ s, A (α I) * U I) =
          ((T * ∑ I ∈ s, ‖U I‖ / (Ideal.absNorm I.val:ℝ) : ℝ) : ℂ) := by
  let P := fun x : F => ∃ I, ttInBlock C c E T X I ∧ α I = x
  let A := fun x : F => if h : P x then ttDualWeight T h.choose (U h.choose) else 0
  have he (I) (hi : ttInBlock C c E T X I) : A (α I) = ttDualWeight T I (U I) := by
    have h : P (α I) := ⟨I,hi,rfl⟩
    have heq := tt_generator_inj C α c hc hg h.choose_spec.1.1 hi.1 h.choose_spec.2
    rw [show A (α I) = _ from dif_pos h,heq]
  refine ⟨A,?_,?_,he,?_⟩
  · intro x
    by_cases h : P x
    · obtain ⟨I,hi,rfl⟩ := h
      rw [he I hi]
      exact (tt_dual_weight T I (U I) ht hi.2.1).1
    simp [A,h]
  · intro x hx
    have h : P x := by by_contra hn; exact hx (dif_neg hn)
    refine ⟨h,?_⟩
    obtain ⟨I,hi,rfl⟩ := h
    intro w
    exact tt_generator_norm c hc I _ (by rw [hg,hi.1]) w.val (hi.2.2.2.2 _ w.property)
  intro s hs
  rw [Finset.mul_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun I hi => ?_
  rw [he I (hs I hi)]
  exact (tt_dual_weight T I (U I) ht (hs I hi).2.1).2

end QuadraticTwists.Hilbert.Hecke
