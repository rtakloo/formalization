import HilbertTTBalancedGenerator
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! §27, v1 lines 6124–6146. Refine the ordinary ideal class cover by
the finitely many realized sign patterns of generators. A multiplier
with the same signs makes the generator totally positive. No assertion
of uniqueness of the resulting inverse representatives is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Oscillation Finset
open scoped Classical nonZeroDivisors
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
local notation "R" => 𝓞 F
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "D" => (Ideal (𝓞 F))⁰
set_option maxHeartbeats 1400000

theorem tt_narrow_cover :
    ∃ T : Finset (Ideal R), (∀ C ∈ T, C ≠ 0) ∧ ∀ I : D, ∃ C ∈ T,
      ∃ a : R, Ideal.span {a} = C*I.val ∧ ∀ w : V, 0 < a₀ (a:F) w := by
  let s : R⁰ → V → Bool := fun a w => decide (0 < a₀ (a.val:F) w)
  let b : Set.range s → R⁰ := fun i => i.property.choose
  let c : ClassGroup R → D := fun g => (ClassGroup.mk0_surjective g).choose
  let f : ClassGroup R × Set.range s → Ideal R :=
    fun p => Ideal.span {(b p.2).val} * (c p.1).val
  refine ⟨univ.image f,?_,?_⟩
  · intro C h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    exact mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp (nonZeroDivisors.coe_ne_zero _))
      (nonZeroDivisors.coe_ne_zero _)
  intro I
  let g := (ClassGroup.mk0 I)⁻¹
  have hc : ClassGroup.mk0 (c g) = g := (ClassGroup.mk0_surjective g).choose_spec
  obtain ⟨x,hx,h⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hc
  let a : R⁰ := ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr hx⟩
  let i : Set.range s := ⟨s a,a,rfl⟩
  let y := (b i).val
  refine ⟨f (g,i),mem_image.mpr ⟨(g,i),mem_univ _,rfl⟩,y*x,?_,?_⟩
  · change Ideal.span {y*x} = Ideal.span {y} * (c g).val * I.val
    rw [mul_assoc,h,Ideal.span_singleton_mul_span_singleton]
  intro w
  have he : s (b i) = s a := i.property.choose_spec
  have hs : 0 < a₀ (y:F) w ↔ 0 < a₀ (x:F) w := by
    simpa only [s,decide_eq_decide] using congrFun he w
  have hn (z : R) (hz : z ≠ 0) : a₀ (z:F) w ≠ 0 := by
    unfold arch
    exact (map_ne_zero _).mpr (by simpa using hz)
  have hy : y ≠ 0 := nonZeroDivisors.coe_ne_zero _
  rw [show a₀ ((y*x : R):F) w = a₀ (y:F) w * a₀ (x:F) w by simp [arch]]
  rcases lt_or_gt_of_ne (hn x hx) with hneg|hpos
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt (mt hs.mp (not_lt.mpr hneg.le)))
      (hn y hy)) hneg
  · exact mul_pos (hs.mpr hpos) hpos

theorem tt_narrow_selection :
    ∃ (T : Finset (Ideal R)) (B : ℝ) (C : D → Ideal R) (α : D → F),
      1 ≤ B ∧ (∀ c ∈ T, c ≠ 0) ∧ ∀ I : D, C I ∈ T ∧
      FractionalIdeal.spanSingleton R⁰ (α I) =
        (↑(C I * I.val) : FractionalIdeal R⁰ F) ∧
      ∀ w : V, 0 < a₀ (α I) w ∧
        let P := (Ideal.absNorm (C I * I.val):ℝ) ^ (1 / (Fintype.card V : ℝ))
        P/B ≤ a₀ (α I) w ∧ a₀ (α I) w ≤ B*P := by
  obtain ⟨T,hT,h⟩ := tt_narrow_cover F
  obtain ⟨B,hB,hb⟩ := tt_balanced_generator F
  choose C hC hc using h
  choose α hα ha using fun I => hb (C I) I.val (hc I)
  exact ⟨T,B,C,α,hB,hT,fun I => ⟨hC I,hα I,ha I⟩⟩

end QuadraticTwists.Hilbert.Hecke
